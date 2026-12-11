// Independent C++20 + GNU MP (libgmp.so.10) certified verifier for OEIS A113010
// Referee audit of BLG-OM-24E99B5B (veira8897) + extension to d <= 100000 (n < 10^100000).

#include <cmath>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <string>

struct mpz_raw {
    int _mp_alloc;
    int _mp_size;
    void* _mp_d;
};

extern "C" {
    void __gmpz_init(mpz_raw* x);
    void __gmpz_clear(mpz_raw* x);
    void __gmpz_ui_pow_ui(mpz_raw* rop, unsigned long base, unsigned long exp);
    char* __gmpz_get_str(char* str, int base, const mpz_raw* op);
}

struct Rec {
    unsigned long d;
    unsigned long s;
    unsigned long dig_sum;
    long defect;
};

static inline std::pair<unsigned long, unsigned long> exact_len_sum(
    mpz_raw& z, std::vector<char>& buf, unsigned long base, unsigned long exp
) {
    __gmpz_ui_pow_ui(&z, base, exp);
    __gmpz_get_str(buf.data(), 10, &z);
    unsigned long len = 0, sum = 0;
    const char* p = buf.data();
    while (p[len] != '\0') {
        sum += static_cast<unsigned long>(p[len] - '0');
        ++len;
    }
    return {len, sum};
}

int main(int argc, char** argv) {
    unsigned long max_d = 100000;
    if (argc >= 2) max_d = std::stoul(argv[1]);

    auto t0 = std::chrono::steady_clock::now();

    mpz_raw z;
    __gmpz_init(&z);
    std::vector<char> buf(max_d + 512, 0);

    std::vector<Rec> fixed_pts;
    std::vector<Rec> nonpos;
    Rec min_pos_d3{0, 0, 0, 999999999L};
    Rec min_pos_50k_100k{0, 0, 0, 999999999L};

    unsigned long cand_5k = 0, cand_10k = 0, cand_15k = 0, cand_25k = 0, cand_50k = 0, cand_total = 0;
    unsigned long zero_d_50k = 0, zero_d_total = 0;
    unsigned long gmp_evals_50k = 0, gmp_evals_total = 0;
    uint64_t fnv_15k = 14695981039346656037ULL;
    uint64_t fnv_50k = 14695981039346656037ULL;
    uint64_t fnv_100k = 14695981039346656037ULL;

    for (unsigned long n = 1; n <= 9; ++n) {
        ++cand_5k; ++cand_10k; ++cand_15k; ++cand_25k; ++cand_50k; ++cand_total;
        if (n == 1) {
            fixed_pts.push_back({1, 1, 1, 0});
            nonpos.push_back({1, 1, 1, 0});
        }
        uint64_t mix = 1ULL * 1000003ULL + n * 9176ULL + 1ULL;
        fnv_15k = (fnv_15k ^ mix) * 1099511628211ULL;
        fnv_50k = (fnv_50k ^ mix) * 1099511628211ULL;
        fnv_100k = (fnv_100k ^ mix) * 1099511628211ULL;
    }

    const long double eps = 1e-6L;
    for (unsigned long d = 2; d <= max_d; ++d) {
        long double lg = std::log10(static_cast<long double>(d));
        long double lo_real = (static_cast<long double>(d - 1) - eps) / lg;
        long double hi_real = (static_cast<long double>(d) + eps) / lg;
        unsigned long s_lo = (lo_real > 1.0L) ? static_cast<unsigned long>(std::ceil(lo_real)) : 1UL;
        unsigned long s_hi = static_cast<unsigned long>(std::floor(hi_real));

        unsigned long found_for_d = 0;
        for (unsigned long s = s_lo; s <= s_hi; ++s) {
            ++gmp_evals_total;
            if (d <= 50000) ++gmp_evals_50k;
            auto [len, dsum] = exact_len_sum(z, buf, d, s);
            if (len == d) {
                ++found_for_d;
                ++cand_total;
                if (d <= 5000) ++cand_5k;
                if (d <= 10000) ++cand_10k;
                if (d <= 15000) ++cand_15k;
                if (d <= 25000) ++cand_25k;
                if (d <= 50000) ++cand_50k;

                uint64_t mix = d * 1000003ULL + s * 9176ULL + dsum;
                if (d <= 15000) fnv_15k = (fnv_15k ^ mix) * 1099511628211ULL;
                if (d <= 50000) fnv_50k = (fnv_50k ^ mix) * 1099511628211ULL;
                fnv_100k = (fnv_100k ^ mix) * 1099511628211ULL;

                long defect = static_cast<long>(dsum) - static_cast<long>(s);
                if (defect == 0) fixed_pts.push_back({d, s, dsum, defect});
                if (defect <= 0) nonpos.push_back({d, s, dsum, defect});
                if (d >= 3 && defect > 0 && defect < min_pos_d3.defect) {
                    min_pos_d3 = {d, s, dsum, defect};
                }
                if (d > 50000 && defect > 0 && defect < min_pos_50k_100k.defect) {
                    min_pos_50k_100k = {d, s, dsum, defect};
                }
            }
        }
        if (found_for_d == 0) {
            ++zero_d_total;
            if (d <= 50000) ++zero_d_50k;
        }
    }

    __gmpz_clear(&z);
    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();

    std::printf("MAX_D=%lu ELAPSED_SEC=%.4f GMP_EVALS_50K=%lu GMP_EVALS_TOTAL=%lu\n",
                max_d, elapsed, gmp_evals_50k, gmp_evals_total);
    std::printf("CANDIDATES_D5000=%lu D10000=%lu D15000=%lu D25000=%lu D50000=%lu TOTAL=%lu\n",
                cand_5k, cand_10k, cand_15k, cand_25k, cand_50k, cand_total);
    std::printf("ZERO_D_50K=%lu ZERO_D_TOTAL=%lu\n", zero_d_50k, zero_d_total);
    std::printf("FNV64_D15000=0x%016llx FNV64_D50000=0x%016llx FNV64_D100000=0x%016llx\n",
                (unsigned long long)fnv_15k, (unsigned long long)fnv_50k, (unsigned long long)fnv_100k);
    std::printf("FIXED_COUNT=%zu\n", fixed_pts.size());
    for (const auto& r : fixed_pts) {
        std::printf("  FIXED: d=%lu s=%lu dig_sum=%lu\n", r.d, r.s, r.dig_sum);
    }
    std::printf("NONPOS_COUNT=%zu\n", nonpos.size());
    for (const auto& r : nonpos) {
        std::printf("  NONPOS: d=%lu s=%lu dig_sum=%lu defect=%ld\n", r.d, r.s, r.dig_sum, r.defect);
    }
    std::printf("MIN_POS_D_GE_3: d=%lu s=%lu dig_sum=%lu defect=+%ld\n",
                min_pos_d3.d, min_pos_d3.s, min_pos_d3.dig_sum, min_pos_d3.defect);
    if (max_d > 50000) {
        std::printf("MIN_POS_50K_100K: d=%lu s=%lu dig_sum=%lu defect=+%ld\n",
                    min_pos_50k_100k.d, min_pos_50k_100k.s, min_pos_50k_100k.dig_sum, min_pos_50k_100k.defect);
    }
    return 0;
}
