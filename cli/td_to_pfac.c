/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 ProofRun Contributors
 *
 * td_to_pfac.c — Zero-dependency quad-double (212-bit) Cholesky factorizer
 * converting triple-double SDP dual solutions (`*_Y_td.bin` + names list)
 * into rounded lower-triangular `b = 64` (`slot_bits = 80`) `PFAC` witness files.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { double x[4]; } qd_t;

static inline double two_sum(double a, double b, double *err) {
    double s = a + b;
    double bb = s - a;
    *err = (a - (s - bb)) + (b - bb);
    return s;
}

static inline double quick_two_sum(double a, double b, double *err) {
    double s = a + b;
    *err = b - (s - a);
    return s;
}

static inline double two_prod(double a, double b, double *err) {
    double p = a * b;
    *err = fma(a, b, -p);
    return p;
}

static inline void renorm4(double *c0, double *c1, double *c2, double *c3, double *c4) {
    double s0, s1, s2 = 0.0, s3 = 0.0;
    s0 = quick_two_sum(*c3, *c4, c4);
    s0 = quick_two_sum(*c2, s0, c3);
    s0 = quick_two_sum(*c1, s0, c2);
    *c0 = quick_two_sum(*c0, s0, c1);
    s0 = *c0; s1 = *c1;
    if (s1 != 0.0) {
        s1 = quick_two_sum(s1, *c2, &s2);
        if (s2 != 0.0) {
            s2 = quick_two_sum(s2, *c3, &s3);
            if (s3 != 0.0) s3 += *c4;
            else s2 += *c4;
        } else {
            s1 = quick_two_sum(s1, *c3, &s2);
            if (s2 != 0.0) s2 = quick_two_sum(s2, *c4, &s3);
            else s1 = quick_two_sum(s1, *c4, &s2);
        }
    } else {
        s0 = quick_two_sum(s0, *c2, &s1);
        if (s1 != 0.0) s1 = quick_two_sum(s1, *c3, &s2);
        else s0 = quick_two_sum(s0, *c3, &s1);
        if (s2 != 0.0) s2 = quick_two_sum(s2, *c4, &s3);
        else if (s1 != 0.0) s1 = quick_two_sum(s1, *c4, &s2);
        else s0 = quick_two_sum(s0, *c4, &s1);
    }
    *c0 = s0; *c1 = s1; *c2 = s2; *c3 = s3;
}

static inline qd_t qd_renorm(double a0, double a1, double a2, double a3, double a4) {
    renorm4(&a0, &a1, &a2, &a3, &a4);
    qd_t r = {{a0, a1, a2, a3}};
    return r;
}

static inline void three_sum(double *a, double *b, double *c) {
    double t1, t2, t3;
    t1 = two_sum(*a, *b, &t2);
    *a = two_sum(*c, t1, &t3);
    *b = two_sum(t2, t3, c);
}

static inline void three_sum2(double *a, double *b, double *c) {
    double t1, t2, t3;
    t1 = two_sum(*a, *b, &t2);
    *a = two_sum(*c, t1, &t3);
    *b = t2 + t3;
}

static inline qd_t qd_add(qd_t a, qd_t b) {
    double s0, s1, s2, s3, t0, t1, t2, t3;
    s0 = two_sum(a.x[0], b.x[0], &t0);
    s1 = two_sum(a.x[1], b.x[1], &t1);
    s2 = two_sum(a.x[2], b.x[2], &t2);
    s3 = two_sum(a.x[3], b.x[3], &t3);
    s1 = two_sum(s1, t0, &t0);
    three_sum(&s2, &t0, &t1);
    three_sum2(&s3, &t0, &t2);
    t0 = t0 + t1 + t3;
    return qd_renorm(s0, s1, s2, s3, t0);
}

static inline qd_t qd_neg(qd_t a) {
    qd_t r = {{-a.x[0], -a.x[1], -a.x[2], -a.x[3]}};
    return r;
}

static inline qd_t qd_sub(qd_t a, qd_t b) {
    return qd_add(a, qd_neg(b));
}

static inline qd_t qd_mul(qd_t a, qd_t b) {
    double p0, p1, p2, p3, p4, p5;
    double q0, q1, q2, q3, q4, q5;
    double t0, t1, s0, s1, s2;
    p0 = two_prod(a.x[0], b.x[0], &q0);
    p1 = two_prod(a.x[0], b.x[1], &q1);
    p2 = two_prod(a.x[1], b.x[0], &q2);
    p3 = two_prod(a.x[0], b.x[2], &q3);
    p4 = two_prod(a.x[1], b.x[1], &q4);
    p5 = two_prod(a.x[2], b.x[0], &q5);
    three_sum(&p1, &p2, &q0);
    three_sum(&p2, &q1, &q2);
    three_sum(&p3, &p4, &p5);
    s0 = two_sum(p2, p3, &t0);
    s1 = two_sum(q1, p4, &t1);
    s2 = q2 + p5;
    s1 = two_sum(s1, t0, &t0);
    s2 += (t0 + t1);
    s1 += a.x[0]*b.x[3] + a.x[1]*b.x[2] + a.x[2]*b.x[1] + a.x[3]*b.x[0] + q0 + q3 + q4 + q5;
    return qd_renorm(p0, p1, s0, s1, s2);
}

static inline qd_t qd_mul_d(qd_t a, double b) {
    double p0, p1, p2, p3, q0, q1, q2, q3;
    p0 = two_prod(a.x[0], b, &q0);
    p1 = two_prod(a.x[1], b, &q1);
    p2 = two_prod(a.x[2], b, &q2);
    p3 = a.x[3] * b;
    double s1 = two_sum(p1, q0, &q0);
    double s2 = p2;
    three_sum(&s2, &q0, &q1);
    double s3 = p3;
    three_sum2(&s3, &q0, &q2);
    q0 += q1;
    return qd_renorm(p0, s1, s2, s3, q0);
}

static inline qd_t qd_div(qd_t a, qd_t b) {
    double q0 = a.x[0] / b.x[0];
    qd_t r = qd_sub(a, qd_mul_d(b, q0));
    double q1 = r.x[0] / b.x[0];
    r = qd_sub(r, qd_mul_d(b, q1));
    double q2 = r.x[0] / b.x[0];
    r = qd_sub(r, qd_mul_d(b, q2));
    double q3 = r.x[0] / b.x[0];
    r = qd_sub(r, qd_mul_d(b, q3));
    double q4 = r.x[0] / b.x[0];
    return qd_renorm(q0, q1, q2, q3, q4);
}

static inline qd_t qd_sqrt(qd_t a) {
    if (a.x[0] <= 0.0) { qd_t z = {{0,0,0,0}}; return z; }
    qd_t x = {{1.0 / sqrt(a.x[0]), 0.0, 0.0, 0.0}};
    qd_t half_a = qd_mul_d(a, 0.5);
    qd_t half = {{0.5, 0.0, 0.0, 0.0}};
    for (int it = 0; it < 4; ++it) {
        qd_t ax2 = qd_mul(half_a, qd_mul(x, x));
        x = qd_add(x, qd_mul(x, qd_sub(half, ax2)));
    }
    return qd_mul(a, x);
}

static inline qd_t qd_from_td(double d0, double d1, double d2) {
    qd_t a = {{d0, 0, 0, 0}}, b = {{d1, 0, 0, 0}}, c = {{d2, 0, 0, 0}};
    return qd_add(qd_add(a, b), c);
}

/* Convert qd * 2^64 to exact nearest signed 80-bit (10-byte) two's complement integer */
static void qd_to_i80_scaled(qd_t v, int frac_bits, uint8_t out[10]) {
    /* Scale all 4 limbs by 2^frac_bits using ldexp (exact power of 2!) */
    double s[4];
    for (int i = 0; i < 4; ++i) s[i] = ldexp(v.x[i], frac_bits);
    /* Split into integer + fractional parts accurately using __int128 */
    __int128 acc = 0;
    double rem = 0.0;
    for (int i = 0; i < 4; ++i) {
        double x = s[i];
        if (x == 0.0) continue;
        double tr = trunc(x);
        rem += (x - tr);
        if (fabs(tr) < 1.7e38) {
            /* Convert exact double integer to __int128 via ldexp decomposition */
            int neg = (tr < 0.0);
            double a = fabs(tr);
            __int128 v128 = 0;
            if (a < 18446744073709551616.0) {
                v128 = (__int128)(uint64_t)a;
            } else {
                int e;
                double m = frexp(a, &e);
                /* a = m * 2^e, m in [0.5, 1), 53 bits in m */
                uint64_t mant = (uint64_t)ldexp(m, 53);
                int sh = e - 53;
                v128 = ((__int128)mant) << sh;
            }
            acc += neg ? -v128 : v128;
        }
    }
    /* Round remaining fractional part (in [-4, 4]) to nearest integer (half away from zero / llround) */
    acc += (__int128)llround(rem);
    unsigned __int128 u = (unsigned __int128)acc;
    for (int b = 0; b < 10; ++b) {
        out[b] = (uint8_t)((u >> (8 * b)) & 0xFF);
    }
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <Y_td.bin> <names.txt> <out_dir> [frac_bits=64]\n", argv[0]);
        return 1;
    }
    const char *ybin_path = argv[1];
    const char *names_path = argv[2];
    const char *out_dir = argv[3];
    int frac_bits = (argc >= 5) ? atoi(argv[4]) : 64;
    int slot_bits = 80;

    FILE *fn = fopen(names_path, "r");
    if (!fn) { perror("names.txt"); return 1; }
    char names[512][128];
    int nnames = 0;
    while (nnames < 512 && fgets(names[nnames], sizeof(names[nnames]), fn)) {
        size_t l = strlen(names[nnames]);
        while (l > 0 && (names[nnames][l-1] == '\n' || names[nnames][l-1] == '\r')) names[nnames][--l] = 0;
        if (l > 0) nnames++;
    }
    fclose(fn);

    FILE *fy = fopen(ybin_path, "rb");
    if (!fy) { perror("Y_td.bin"); return 1; }
    int32_t nb = 0;
    if (fread(&nb, 4, 1, fy) != 1 || nb != nnames) {
        fprintf(stderr, "Block count mismatch: bin=%d names=%d\n", nb, nnames);
        return 1;
    }

    int clamped_total = 0;
    for (int b = 0; b < nb; ++b) {
        int32_t s = 0;
        if (fread(&s, 4, 1, fy) != 1) { fprintf(stderr, "EOF dim\n"); return 1; }
        size_t nn = (size_t)s * (size_t)s;
        double *d0 = (double*)malloc(nn * sizeof(double));
        double *d1 = (double*)malloc(nn * sizeof(double));
        double *d2 = (double*)malloc(nn * sizeof(double));
        if (fread(d0, sizeof(double), nn, fy) != nn ||
            fread(d1, sizeof(double), nn, fy) != nn ||
            fread(d2, sizeof(double), nn, fy) != nn) {
            fprintf(stderr, "EOF data block %d\n", b); return 1;
        }
        /* Lower-triangular storage L[i*(i+1)/2 + j] */
        size_t tri = (size_t)s * (size_t)(s + 1) / 2;
        qd_t *L = (qd_t*)calloc(tri, sizeof(qd_t));

        /* Compute exact symmetrized M(i,j) on the fly (column-major idx = col*s + row) */
        for (int i = 0; i < s; ++i) {
            qd_t *Li = L + (size_t)i * (size_t)(i + 1) / 2;
            for (int j = 0; j < i; ++j) {
                qd_t *Lj = L + (size_t)j * (size_t)(j + 1) / 2;
                qd_t diag = Lj[j];
                if (diag.x[0] == 0.0) {
                    Li[j] = (qd_t){{0,0,0,0}};
                    continue;
                }
                size_t idx1 = (size_t)j * (size_t)s + (size_t)i;
                size_t idx2 = (size_t)i * (size_t)s + (size_t)j;
                qd_t m1 = qd_from_td(d0[idx1], d1[idx1], d2[idx1]);
                qd_t m2 = qd_from_td(d0[idx2], d1[idx2], d2[idx2]);
                qd_t sum = qd_mul_d(qd_add(m1, m2), 0.5);
                for (int k = 0; k < j; ++k) {
                    sum = qd_sub(sum, qd_mul(Li[k], Lj[k]));
                }
                Li[j] = qd_div(sum, diag);
            }
            size_t idxii = (size_t)i * (size_t)s + (size_t)i;
            qd_t sum = qd_from_td(d0[idxii], d1[idxii], d2[idxii]);
            for (int k = 0; k < i; ++k) {
                sum = qd_sub(sum, qd_mul(Li[k], Li[k]));
            }
            if (sum.x[0] <= 0.0) {
                Li[i] = (qd_t){{0,0,0,0}};
                clamped_total++;
            } else {
                Li[i] = qd_sqrt(sum);
            }
        }

        char ppath[1024];
        snprintf(ppath, sizeof(ppath), "%s/%s.pfac", out_dir, names[b]);
        FILE *fo = fopen(ppath, "wb");
        if (!fo) { perror(ppath); return 1; }
        fwrite("PFAC", 1, 4, fo);
        uint32_t hdr[3] = {(uint32_t)s, (uint32_t)frac_bits, (uint32_t)slot_bits};
        fwrite(hdr, 4, 3, fo);
        uint8_t buf[10];
        for (size_t t = 0; t < tri; ++t) {
            qd_to_i80_scaled(L[t], frac_bits, buf);
            fwrite(buf, 1, 10, fo);
        }
        fclose(fo);
        free(L); free(d0); free(d1); free(d2);
    }
    fclose(fy);
    printf("Wrote %d PFAC files to %s (clamped_diag=%d)\n", nb, out_dir, clamped_total);
    return 0;
}
