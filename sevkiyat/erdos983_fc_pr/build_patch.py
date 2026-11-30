import hashlib
import os
import pathlib
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path('/home/alp/workspace/agent-hub/projects')
FC_UPSTREAM = pathlib.Path('/home/alp/workspace/matematik-hatti/fc-upstream')
SRC_LEAN = ROOT / 'formal/Erdos983UpperBoundMathlib.lean'
OUT_DIR = ROOT / 'sevkiyat/erdos983_fc_pr'


def extract_helpers_and_theorem(src: str) -> tuple[str, str]:
    idx_h1 = src.find('private lemma primeCounting_eq_card_filter_range')
    idx_dup = src.find('private lemma f_le_primeCounting')
    idx_h2 = src.find('private lemma eq_of_mem_primeFactors_of_sqrt_lt')
    idx_thm = src.find('theorem erdos_983.variants.upper_bound (n : ℕ) :')
    assert min(idx_h1, idx_dup, idx_h2, idx_thm) != -1, 'expected declarations missing'
    assert idx_h1 < idx_dup < idx_h2 < idx_thm, 'unexpected declaration order'

    helper_1 = '@[category API, AMS 11]\n' + src[idx_h1:idx_dup].strip()
    helper_2 = '@[category API, AMS 11]\n' + src[idx_h2:idx_thm].strip()
    helpers = helper_1 + '\n\n' + helper_2

    thm_full = src[idx_thm:].replace('end Erdos983', '').strip()
    thm_full = thm_full.replace('f_le_primeCounting', 'erdos_983.variants.le_primeCounting')

    long_rewrites = [
        (
            '      calc ∑ p ∈ P1, (Ap p).card = ∑ _p ∈ P1, 1 := '
            'Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2',
            '      calc ∑ p ∈ P1, (Ap p).card = ∑ _p ∈ P1, 1 :=\n'
            '            Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2',
        ),
        (
            '            _ ≤ ∑ p ∈ T, (Ap p).card := '
            'Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (hTP2 hp)).2',
            '            _ ≤ ∑ p ∈ T, (Ap p).card :=\n'
            '              Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (hTP2 hp)).2',
        ),
        (
            '          Finset.union_subset (Finset.filter_subset _ _) '
            '(Finset.Subset.trans hUP1 (Finset.filter_subset _ _))',
            '          Finset.union_subset (Finset.filter_subset _ _)\n'
            '            (Finset.Subset.trans hUP1 (Finset.filter_subset _ _))',
        ),
    ]
    for old_line, new_lines in long_rewrites:
        assert old_line in thm_full, f'missing expected long line: {old_line}'
        thm_full = thm_full.replace(old_line, new_lines, 1)

    return helpers, thm_full


def build_patched_text() -> str:
    src = SRC_LEAN.read_text('utf-8')
    helpers, thm_full = extract_helpers_and_theorem(src)

    up_path = FC_UPSTREAM / 'FormalConjectures/ErdosProblems/983.lean'
    up_txt = up_path.read_text('utf-8')
    dd = chr(36) * 2
    target_block = (
        '/--\n'
        'Erdős and Straus [Er70b, p. 139, (14)] proved\n'
        f'{dd}f(\\pi(n)+1,n)\\leq 2\\pi(n^{{1/2}})+1.{dd}\n'
        '-/\n'
        '@[category research solved, AMS 11]\n'
        'theorem erdos_983.variants.upper_bound (n : ℕ) :\n'
        '    f (Nat.primeCounting n + 1) n ≤ 2 * Nat.primeCounting (Nat.sqrt n) + 1 := by\n'
        '  sorry'
    )
    assert target_block in up_txt, 'target_block not found in upstream 983.lean'

    header_prefix = target_block.split('theorem erdos_983.variants.upper_bound')[0]
    replacement = helpers + '\n\n' + header_prefix + thm_full
    new_txt = up_txt.replace(target_block, replacement, 1)

    max_len = max(len(line) for line in new_txt.splitlines())
    assert max_len <= 100, f'line length {max_len} exceeds 100 columns'
    return new_txt


def main() -> None:
    new_txt = build_patched_text()
    tmp = pathlib.Path(tempfile.mkdtemp(prefix='fc983_'))
    try:
        repo = tmp / 'repo'
        subprocess.run(
            ['git', 'clone', '--quiet', '--no-hardlinks', str(FC_UPSTREAM), str(repo)],
            check=True,
        )
        subprocess.run(
            ['git', '-C', str(repo), 'checkout', '-q', '-b', 'feat/prove-erdos-983-upper-bound'],
            check=True,
        )
        (repo / 'FormalConjectures/ErdosProblems/983.lean').write_text(new_txt, 'utf-8')
        subprocess.run(
            ['git', '-C', str(repo), 'add', 'FormalConjectures/ErdosProblems/983.lean'],
            check=True,
        )
        git_env = os.environ.copy()
        git_env['GIT_AUTHOR_DATE'] = '2026-11-29T20:06:45+03:00'
        git_env['GIT_COMMITTER_DATE'] = '2026-11-29T20:06:45+03:00'
        subprocess.run(
            [
                'git', '-C', str(repo),
                '-c', 'user.name=Alp Albayrak',
                '-c', 'user.email=228809519+alpalbayrak91-boop@users.noreply.github.com',
                'commit', '-q', '-m',
                'feat(ErdosProblems/983): prove erdos_983.variants.upper_bound',
            ],
            env=git_env,
            check=True,
        )
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        patch_res = subprocess.run(
            ['git', '-C', str(repo), 'format-patch', '-1', 'HEAD', '--stdout'],
            check=True,
            capture_output=True,
            text=True,
        )
        patch_file = OUT_DIR / '0001-prove-erdos-983-upper-bound.patch'
        patch_file.write_text(patch_res.stdout, 'utf-8')
        b = patch_file.read_bytes()
        digest = hashlib.sha256(b).hexdigest()
        sha_file = OUT_DIR / '0001-prove-erdos-983-upper-bound.patch.sha256'
        sha_file.write_text(f'{digest}  0001-prove-erdos-983-upper-bound.patch\n', 'utf-8')

        for ref in ('main', 'origin/main'):
            ref_repo = tmp / f'chk_{ref.replace("/", "_")}'
            subprocess.run(
                ['git', 'clone', '--quiet', '--no-hardlinks', str(FC_UPSTREAM), str(ref_repo)],
                check=True,
            )
            subprocess.run(['git', '-C', str(ref_repo), 'checkout', '-q', ref], check=True)
            chk = subprocess.run(
                ['git', '-C', str(ref_repo), 'apply', '--check', str(patch_file)],
                capture_output=True,
                text=True,
            )
            print(f'GIT_APPLY_CHECK[{ref}]_RC=', chk.returncode, 'STDERR=', chk.stderr.strip())
            assert chk.returncode == 0, f'git apply --check failed on {ref}: {chk.stderr}'

        print('MAX_LINE_LEN=', max(len(line) for line in new_txt.splitlines()))
        print('PATCH_FILE=', patch_file, len(b), 'B', 'sha256=', digest)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == '__main__':
    main()
