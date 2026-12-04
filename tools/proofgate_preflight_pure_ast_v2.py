def proofgate_preflight_v2(
    source,
    expected_theorem_name,
    expected_signature,
    hub_runner,
    host_runner,
):
    ws = " \t\r\n"
    id_start = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_"
    id_cont = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'"
    forbidden_tokens = (
        "sorry",
        "admit",
        "native_decide",
        "bv_decide",
        "axiom",
        "sorryAx",
        "ofReduceBool",
        "ofReduceNat",
        "trustCompiler",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
        "implemented_by",
        "extern",
        "dbg_trace",
        "println",
        "eprintln",
        "logInfo",
    )
    forbidden_hashes = ("#eval", "#reduce", "#guard_msgs")
    allowed_axioms = ("propext", "Classical.choice", "Quot.sound")

    stripped_chars = []
    i = 0
    in_string = False
    escape = False
    in_line_comment = False
    block_depth = 0

    while source[i:] != "":
        ch = source[i]
        nxt = source[i + 1 : i + 2]
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                stripped_chars += ["\n"]
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    stripped_chars += ["\n"]
                i += 1
        elif in_string:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == '"':
                in_string = False
                stripped_chars += [" "]
            i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line_comment = True
                i += 2
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            elif ch == "\u00ab" or ch == "\u00bb":
                # Strip Lean guillemet escaping so Lean.«ofReduceBool» cannot evade scanning
                i += 1
            else:
                stripped_chars += [ch]
                i += 1

    if block_depth != 0:
        return (False, "UNCLOSED_COMMENT", "block_depth", "none")

    clean = ""
    for c in stripped_chars:
        clean += c

    tokens = []
    k = 0
    while clean[k:] != "":
        ch = clean[k]
        if ch in ws:
            k += 1
        elif ch == "#":
            j = k + 1
            while clean[j:] != "" and clean[j] in id_cont:
                j += 1
            htok = clean[k:j]
            tokens += [(htok, k, j)]
            for fhash in forbidden_hashes:
                if htok == fhash:
                    return (False, "FORBIDDEN_DIRECTIVE", htok, "none")
            k = j
        elif ch in id_start:
            j = k + 1
            while clean[j:] != "" and (clean[j] in id_cont or clean[j] == "."):
                j += 1
            tok = clean[k:j]
            tokens += [(tok, k, j)]
            for bad in forbidden_tokens:
                if tok == bad:
                    return (False, "FORBIDDEN_CONSTRUCT", tok, "none")
            # Also inspect every dot-separated segment so spaced/qualified forms cannot bypass
            seg = ""
            si = 0
            while tok[si:] != "":
                sc = tok[si]
                if sc == ".":
                    if seg != "":
                        for bad in forbidden_tokens:
                            if seg == bad:
                                return (False, "FORBIDDEN_CONSTRUCT", tok, "none")
                        seg = ""
                else:
                    seg += sc
                si += 1
            if seg != "":
                for bad in forbidden_tokens:
                    if seg == bad:
                        return (False, "FORBIDDEN_CONSTRUCT", tok, "none")
            k = j
        elif clean[k : k + 2] == ":=":
            tokens += [(":=", k, k + 2)]
            k += 2
        else:
            tokens += [(ch, k, k + 1)]
            k += 1

    exp_norm = ""
    prev_space = True
    m = 0
    while expected_signature[m:] != "":
        c = expected_signature[m]
        if c in ws:
            if not prev_space:
                exp_norm += " "
                prev_space = True
        else:
            exp_norm += c
            prev_space = False
        m += 1
    if exp_norm != "" and exp_norm[-1:] == " ":
        exp_norm = exp_norm[:-1]

    found_target = False
    extracted_sig = ""
    t_idx = 0
    while tokens[t_idx:] != []:
        tok, start_pos, end_pos = tokens[t_idx]
        if (tok == "theorem" or tok == "lemma") and tokens[t_idx + 1 :] != []:
            next_tok, n_start, n_end = tokens[t_idx + 1]
            if next_tok == expected_theorem_name:
                found_target = True
                depth = 0
                scan = t_idx + 2
                sig_end = -1
                while tokens[scan:] != []:
                    s_tok, s_start, s_end = tokens[scan]
                    if s_tok in ("(", "{", "[", "\u2983"):
                        depth += 1
                    elif s_tok in (")", "}", "]", "\u2984"):
                        if depth > 0:
                            depth -= 1
                    elif s_tok == ":=" and depth == 0:
                        sig_end = s_start
                        break
                    scan += 1
                if sig_end == -1:
                    return (False, "IFADE_DEGISTI", "missing :=", "none")
                raw_sig = clean[n_end:sig_end]
                sig_norm = ""
                p_sp = True
                p = 0
                while raw_sig[p:] != "":
                    rc = raw_sig[p]
                    if rc in ws:
                        if not p_sp:
                            sig_norm += " "
                            p_sp = True
                    else:
                        sig_norm += rc
                        p_sp = False
                    p += 1
                if sig_norm != "" and sig_norm[-1:] == " ":
                    sig_norm = sig_norm[:-1]
                extracted_sig = sig_norm
                break
        t_idx += 1

    if not found_target:
        return (False, "HEDEF_TEOREM_EKSIK", expected_theorem_name, "none")

    if extracted_sig != exp_norm:
        return (False, "IFADE_DEGISTI", extracted_sig, "none")

    payload = source + "\n#print axioms " + expected_theorem_name + "\n"
    backend = "hub_sandbox_lean"
    exit_code, stdout, stderr, status = hub_runner(payload)
    if status == "LEAN_BULKHEAD_BUSY":
        backend = "host_lean_trust0"
        host_flags = ("--trust=0", "-DwarningAsError=true")
        exit_code, stdout, stderr, status = host_runner(payload, host_flags)

    if exit_code != 0 or status != "OK":
        return (False, "LEAN_EXEC_FAILED", status, backend)

    quoted_name = "'" + expected_theorem_name + "'"
    no_ax_marker = "does not depend on any axioms"
    dep_ax_marker = "depends on axioms:"
    marker_len = 18

    report_count = 0
    line_start = 0
    pos = 0
    out_with_nl = stdout + "\n"
    while out_with_nl[pos:] != "":
        if out_with_nl[pos] == "\n":
            line = out_with_nl[line_start:pos]
            line_start = pos + 1
            has_name = False
            ni = 0
            while line[ni:] != "":
                mi = 0
                matched = True
                while quoted_name[mi:] != "":
                    if line[ni + mi : ni + mi + 1] != quoted_name[mi]:
                        matched = False
                        break
                    mi += 1
                if matched:
                    has_name = True
                    break
                ni += 1
            if has_name:
                is_no_ax = False
                ai = 0
                while line[ai:] != "":
                    mi = 0
                    matched = True
                    while no_ax_marker[mi:] != "":
                        if line[ai + mi : ai + mi + 1] != no_ax_marker[mi]:
                            matched = False
                            break
                        mi += 1
                    if matched:
                        is_no_ax = True
                        break
                    ai += 1
                if is_no_ax:
                    report_count += 1
                else:
                    di = 0
                    dep_pos = -1
                    while line[di:] != "":
                        mi = 0
                        matched = True
                        while dep_ax_marker[mi:] != "":
                            if line[di + mi : di + mi + 1] != dep_ax_marker[mi]:
                                matched = False
                                break
                            mi += 1
                        if matched:
                            dep_pos = di + marker_len
                            break
                        di += 1
                    if dep_pos != -1:
                        report_count += 1
                        rest = line[dep_pos:]
                        ri = 0
                        cur = ""
                        while rest[ri:] != "":
                            rc = rest[ri]
                            if rc in " \t\r,[]":
                                if cur != "":
                                    ok_ax = False
                                    for allow in allowed_axioms:
                                        if cur == allow:
                                            ok_ax = True
                                            break
                                    if not ok_ax:
                                        return (False, "DISALLOWED_AXIOM", cur, backend)
                                    cur = ""
                            else:
                                cur += rc
                            ri += 1
                        if cur != "":
                            ok_ax = False
                            for allow in allowed_axioms:
                                if cur == allow:
                                    ok_ax = True
                                    break
                            if not ok_ax:
                                return (False, "DISALLOWED_AXIOM", cur, backend)
        pos += 1

    if report_count == 0:
        return (False, "MISSING_AXIOM_REPORT", expected_theorem_name, backend)
    if report_count != 1:
        return (False, "STDOUT_SPOOF_DETECTED", expected_theorem_name, backend)

    return (True, "OK", extracted_sig, backend)
