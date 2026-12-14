// Rigorous C++20 IEEE-754 outward-rounded interval verifier for 2D sub-simplex dual-weight
// certificates (Claim 1: Subsimplex52PointwiseCert -> M_53 <= (53/52) log 53 - 1/10000).
// Compile with: g++ -std=c++20 -O3 -frounding-math verify_subsimplex53.cpp -o verify_subsimplex53

#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <regex>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

#pragma STDC FENV_ACCESS ON

[[noreturn]] void fail(const std::string& msg) {
    std::cerr << "FAIL: " << msg << "\n";
    std::exit(1);
}

struct Iv {
    double lo;
    double hi;
};

inline Iv iv_point(double v) { return {v, v}; }

inline Iv iv_rat(int64_t num, int64_t den) {
    if (den <= 0) fail("non-positive denominator");
    volatile double n = static_cast<double>(num);
    volatile double d = static_cast<double>(den);
    std::fesetround(FE_DOWNWARD);
    double lo = n / d;
    std::fesetround(FE_UPWARD);
    double hi = n / d;
    return {lo, hi};
}

inline Iv operator+(Iv a, Iv b) {
    volatile double al = a.lo, bl = b.lo, ah = a.hi, bh = b.hi;
    std::fesetround(FE_DOWNWARD);
    double lo = al + bl;
    std::fesetround(FE_UPWARD);
    double hi = ah + bh;
    return {lo, hi};
}

inline Iv operator-(Iv a, Iv b) {
    volatile double al = a.lo, bh = b.hi, ah = a.hi, bl = b.lo;
    std::fesetround(FE_DOWNWARD);
    double lo = al - bh;
    std::fesetround(FE_UPWARD);
    double hi = ah - bl;
    return {lo, hi};
}

inline Iv operator-(Iv a) { return {-a.hi, -a.lo}; }

inline Iv operator*(Iv a, Iv b) {
    volatile double al = a.lo, ah = a.hi, bl = b.lo, bh = b.hi;
    std::fesetround(FE_DOWNWARD);
    double l1 = al * bl, l2 = al * bh, l3 = ah * bl, l4 = ah * bh;
    double lo = std::min({l1, l2, l3, l4});
    std::fesetround(FE_UPWARD);
    double h1 = al * bl, h2 = al * bh, h3 = ah * bl, h4 = ah * bh;
    double hi = std::max({h1, h2, h3, h4});
    return {lo, hi};
}

inline Iv operator/(Iv a, Iv b) {
    if (b.lo <= 0.0) fail("interval division by non-positive denominator");
    volatile double al = a.lo, ah = a.hi, bl = b.lo, bh = b.hi;
    std::fesetround(FE_DOWNWARD);
    double lo = (al >= 0.0) ? (al / bh) : (al / bl);
    std::fesetround(FE_UPWARD);
    double hi = (ah >= 0.0) ? (ah / bl) : (ah / bh);
    return {lo, hi};
}

inline double iv_abs_hi(Iv a) {
    return std::max(std::abs(a.lo), std::abs(a.hi));
}

static Iv LOG2_IV;

void init_log2() {
    Iv u = iv_rat(1, 3);
    Iv u2 = u * u;
    Iv cur = u;
    Iv acc = {0.0, 0.0};
    for (int m = 0; m < 25; ++m) {
        acc = acc + (cur / iv_point(static_cast<double>(2 * m + 1)));
        cur = cur * u2;
    }
    Iv rem = (iv_point(2.0) * cur) / (iv_point(51.0) * (iv_point(1.0) - u2));
    LOG2_IV = (iv_point(2.0) * acc) + Iv{0.0, rem.hi};
}

Iv iv_log_scalar(double z_val) {
    if (z_val < 1.0) fail("log argument < 1");
    if (z_val == 1.0) return {0.0, 0.0};
    int k = 0;
    double tmp = z_val;
    while (tmp > 1.41421356237) {
        tmp *= 0.5;
        ++k;
    }
    Iv w = iv_point(z_val) / iv_point(static_cast<double>(1ULL << k));
    Iv u = (w - iv_point(1.0)) / (w + iv_point(1.0));
    Iv u2 = u * u;
    Iv cur = u;
    Iv acc = {0.0, 0.0};
    for (int m = 0; m < 15; ++m) {
        acc = acc + (cur / iv_point(static_cast<double>(2 * m + 1)));
        cur = cur * u2;
    }
    double um = iv_abs_hi(u);
    Iv denom = iv_point(1.0) - (Iv{um, um} * Iv{um, um});
    if (denom.lo <= 0.0) fail("log reduction range check failed");
    Iv rem = (iv_point(2.0) * Iv{0.0, iv_abs_hi(cur)}) / (iv_point(31.0) * denom);
    return (iv_point(static_cast<double>(k)) * LOG2_IV) + (iv_point(2.0) * acc) + Iv{-rem.hi, rem.hi};
}

Iv iv_log(Iv z) {
    if (z.lo < 1.0) fail("iv_log domain < 1");
    double lo = (z.lo == 1.0) ? 0.0 : iv_log_scalar(z.lo).lo;
    double hi = (z.hi == 1.0) ? 0.0 : iv_log_scalar(z.hi).hi;
    return {lo, hi};
}

struct TermSpec {
    bool is_rat;
    int p1;
    int p2;
    int64_t num;
    int64_t den;
};

struct WitnessSpec {
    int N = 0;
    int m = 0;
    int64_t gamma_num = 0;
    int64_t gamma_den = 1;
    std::vector<TermSpec> terms;
};

int64_t find_int_field(const std::string& src, const std::string& key) {
    std::regex re("\"" + key + "\"\\s*:\\s*(-?[0-9]+)");
    std::smatch m;
    if (!std::regex_search(src, m, re)) fail("missing JSON integer field: " + key);
    return std::stoll(m[1].str());
}

WitnessSpec parse_witness(const std::string& path) {
    std::ifstream ifs(path);
    if (!ifs) fail("cannot open witness file: " + path);
    std::stringstream buffer;
    buffer << ifs.rdbuf();
    std::string content = buffer.str();

    WitnessSpec spec;
    spec.N = static_cast<int>(find_int_field(content, "N"));
    spec.m = static_cast<int>(find_int_field(content, "m"));
    spec.gamma_num = find_int_field(content, "gamma_num");
    spec.gamma_den = find_int_field(content, "gamma_den");

    auto pos = content.find("\"terms\"");
    if (pos == std::string::npos) fail("missing terms array");
    std::string terms_str = content.substr(pos);
    std::regex obj_re("\\{[^\\}]*\\}");
    auto begin = std::sregex_iterator(terms_str.begin(), terms_str.end(), obj_re);
    auto end = std::sregex_iterator();
    for (auto it = begin; it != end; ++it) {
        std::string obj = it->str();
        TermSpec t{};
        if (obj.find("\"rat\"") != std::string::npos) {
            t.is_rat = true;
            t.p1 = static_cast<int>(find_int_field(obj, "a"));
            t.p2 = static_cast<int>(find_int_field(obj, "b"));
        } else if (obj.find("\"poly\"") != std::string::npos) {
            t.is_rat = false;
            t.p1 = static_cast<int>(find_int_field(obj, "i"));
            t.p2 = static_cast<int>(find_int_field(obj, "j"));
        } else {
            fail("unknown term kind in JSON object");
        }
        t.num = find_int_field(obj, "num");
        t.den = find_int_field(obj, "den");
        spec.terms.push_back(t);
    }
    if (spec.terms.empty()) fail("empty terms in witness");
    return spec;
}

struct Jet1D {
    std::vector<Iv> phi0, phi1, phi2;
    std::vector<Iv> cphi0, cphi1, cphi2;
    Iv m0, m1, m2;
};

struct Jet2D {
    Iv f0, fx, fy, fxx, fxy, fyy;
};

int main(int argc, char** argv) {
    if (argc < 2) fail("usage: verify_subsimplex53 <witness.json> [--override-gamma NUM DEN] [--tamper-first-num DELTA]");
    init_log2();

    std::string witness_path = argv[1];
    bool has_override = false;
    int64_t ov_num = 0, ov_den = 1;
    int64_t tamper_delta = 0;
    int max_depth = 16;

    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--override-gamma" && i + 2 < argc) {
            has_override = true;
            ov_num = std::stoll(argv[++i]);
            ov_den = std::stoll(argv[++i]);
        } else if (arg == "--tamper-first-num" && i + 1 < argc) {
            tamper_delta = std::stoll(argv[++i]);
        } else if (arg == "--max-depth" && i + 1 < argc) {
            max_depth = std::stoi(argv[++i]);
        } else {
            fail("unknown CLI flag: " + arg);
        }
    }

    WitnessSpec spec = parse_witness(witness_path);
    if (spec.N < 1 || spec.m != 1) fail("expected N >= 1 and m == 1");
    int64_t g_num = has_override ? ov_num : spec.gamma_num;
    int64_t g_den = has_override ? ov_den : spec.gamma_den;
    if (g_num < 0 || g_den <= 0) fail("invalid gamma");

    std::set<int> rat_set = {0};
    int max_pdeg = 0;
    for (const auto& t : spec.terms) {
        if (t.is_rat) {
            if (t.p1 < 0 || t.p2 < 0) fail("negative pole parameter");
            rat_set.insert(t.p1);
            rat_set.insert(t.p2);
        } else {
            if (t.p1 < 0 || t.p2 < 0) fail("negative exponent");
            max_pdeg = std::max({max_pdeg, t.p1, t.p2});
        }
    }
    std::vector<int> rat_scales(rat_set.begin(), rat_set.end());
    int n_rat = static_cast<int>(rat_scales.size());
    int b_len = n_rat + max_pdeg;

    std::vector<std::vector<Iv>> c_mat(b_len, std::vector<Iv>(b_len, Iv{0.0, 0.0}));
    for (size_t idx = 0; idx < spec.terms.size(); ++idx) {
        const auto& t = spec.terms[idx];
        int64_t num = t.num + (idx == 0 ? tamper_delta : 0);
        Iv c_iv = iv_rat(num, t.den);
        int i1 = 0, i2 = 0;
        if (t.is_rat) {
            i1 = static_cast<int>(std::find(rat_scales.begin(), rat_scales.end(), t.p1) - rat_scales.begin());
            i2 = static_cast<int>(std::find(rat_scales.begin(), rat_scales.end(), t.p2) - rat_scales.begin());
        } else {
            i1 = (t.p1 == 0) ? 0 : (n_rat - 1 + t.p1);
            i2 = (t.p2 == 0) ? 0 : (n_rat - 1 + t.p2);
        }
        c_mat[i1][i2] = c_mat[i1][i2] + c_iv;
        if (i1 != i2) c_mat[i2][i1] = c_mat[i2][i1] + c_iv;
    }

    Iv log_np1 = iv_log(iv_point(static_cast<double>(spec.N + 1)));
    Iv gamma_iv = iv_rat(g_num, g_den);
    Iv w0_iv = ((log_np1 * iv_point(2.0)) / iv_point(static_cast<double>(spec.N))) - gamma_iv;
    Iv w1_iv = (log_np1 * iv_point(static_cast<double>(spec.N - 1))) / iv_point(static_cast<double>(spec.N));
    Iv two_w1 = iv_point(2.0) * w1_iv;

    std::map<std::pair<double, double>, Jet1D> cache;
    auto get_1d = [&](Iv s_iv) -> const Jet1D& {
        auto key = std::make_pair(s_iv.lo, s_iv.hi);
        auto it = cache.find(key);
        if (it != cache.end()) return it->second;

        Iv oms = iv_point(1.0) - s_iv;
        if (s_iv.lo < 0.0 || oms.lo < 0.0) fail("1D interval out of [0, 1]");
        Jet1D j1;
        j1.phi0.resize(b_len); j1.phi1.resize(b_len); j1.phi2.resize(b_len);
        std::vector<Iv> int0(b_len), int1(b_len), int2(b_len);

        for (int idx = 0; idx < n_rat; ++idx) {
            int a = rat_scales[idx];
            if (a == 0) {
                j1.phi0[idx] = {1.0, 1.0}; j1.phi1[idx] = {0.0, 0.0}; j1.phi2[idx] = {0.0, 0.0};
                int0[idx] = oms; int1[idx] = {-1.0, -1.0}; int2[idx] = {0.0, 0.0};
            } else {
                Iv a_iv = iv_point(static_cast<double>(a));
                Iv u1 = iv_point(1.0) / (iv_point(1.0) + a_iv * s_iv);
                Iv u2 = u1 * u1;
                Iv u3 = u2 * u1;
                j1.phi0[idx] = u1;
                j1.phi1[idx] = -(a_iv * u2);
                j1.phi2[idx] = iv_point(static_cast<double>(2 * a * a)) * u3;

                Iv z = iv_point(1.0) + a_iv * oms;
                Iv zi = iv_point(1.0) / z;
                Iv zi2 = zi * zi;
                int0[idx] = iv_log(z) / a_iv;
                int1[idx] = -zi;
                int2[idx] = -(a_iv * zi2);
            }
        }
        std::vector<Iv> pows(max_pdeg + 2, Iv{1.0, 1.0});
        std::vector<Iv> ompows(max_pdeg + 2, Iv{1.0, 1.0});
        for (int d = 1; d <= max_pdeg + 1; ++d) {
            pows[d] = pows[d - 1] * s_iv;
            ompows[d] = ompows[d - 1] * oms;
        }
        for (int d = 1; d <= max_pdeg; ++d) {
            int idx = n_rat - 1 + d;
            j1.phi0[idx] = pows[d];
            j1.phi1[idx] = iv_point(static_cast<double>(d)) * pows[d - 1];
            j1.phi2[idx] = (d < 2) ? Iv{0.0, 0.0} : (iv_point(static_cast<double>(d * (d - 1))) * pows[d - 2]);
            int0[idx] = ompows[d + 1] / iv_point(static_cast<double>(d + 1));
            int1[idx] = -ompows[d];
            int2[idx] = iv_point(static_cast<double>(d)) * ompows[d - 1];
        }

        j1.cphi0.assign(b_len, Iv{0.0, 0.0});
        j1.cphi1.assign(b_len, Iv{0.0, 0.0});
        j1.cphi2.assign(b_len, Iv{0.0, 0.0});
        j1.m0 = {0.0, 0.0}; j1.m1 = {0.0, 0.0}; j1.m2 = {0.0, 0.0};
        for (int i = 0; i < b_len; ++i) {
            Iv s0{0.0, 0.0}, s1{0.0, 0.0}, s2{0.0, 0.0};
            for (int j = 0; j < b_len; ++j) {
                Iv cij = c_mat[i][j];
                if (cij.lo == 0.0 && cij.hi == 0.0) continue;
                s0 = s0 + cij * j1.phi0[j];
                s1 = s1 + cij * j1.phi1[j];
                s2 = s2 + cij * j1.phi2[j];
            }
            j1.cphi0[i] = s0; j1.cphi1[i] = s1; j1.cphi2[i] = s2;
            j1.m0 = j1.m0 + int0[i] * s0;
            j1.m1 = j1.m1 + (int1[i] * s0 + int0[i] * s1);
            j1.m2 = j1.m2 + (int2[i] * s0 + iv_point(2.0) * (int1[i] * s1) + int0[i] * s2);
        }
        auto res = cache.emplace(key, std::move(j1));
        return res.first->second;
    };

    auto eval_2d = [&](Iv x_iv, Iv y_iv) -> std::pair<Jet2D, Jet2D> {
        const Jet1D& jx = get_1d(x_iv);
        const Jet1D& jy = get_1d(y_iv);
        Iv g0{0,0}, gx{0,0}, gy{0,0}, gxx{0,0}, gxy{0,0}, gyy{0,0};
        for (int i = 0; i < b_len; ++i) {
            g0  = g0  + jx.phi0[i] * jy.cphi0[i];
            gx  = gx  + jx.phi1[i] * jy.cphi0[i];
            gy  = gy  + jx.phi0[i] * jy.cphi1[i];
            gxx = gxx + jx.phi2[i] * jy.cphi0[i];
            gxy = gxy + jx.phi1[i] * jy.cphi1[i];
            gyy = gyy + jx.phi0[i] * jy.cphi2[i];
        }
        Iv w_iv = w0_iv + w1_iv * (x_iv + y_iv);
        Iv gap0  = (w_iv * g0) - jx.m0 - jy.m0;
        Iv gapx  = (w1_iv * g0 + w_iv * gx) - jx.m1;
        Iv gapy  = (w1_iv * g0 + w_iv * gy) - jy.m1;
        Iv gapxx = (two_w1 * gx + w_iv * gxx) - jx.m2;
        Iv gapxy = w1_iv * (gx + gy) + w_iv * gxy;
        Iv gapyy = (two_w1 * gy + w_iv * gyy) - jy.m2;
        return {Jet2D{g0, gx, gy, gxx, gxy, gyy}, Jet2D{gap0, gapx, gapy, gapxx, gapxy, gapyy}};
    };

    struct Node { int level, ix, iy; };
    std::vector<Node> stack = {{1, 0, 0}, {1, 0, 1}};
    int64_t leaves = 0;
    int deepest = 0;
    double min_g_lo = 1e100;
    double min_gap_lo = 1e100;

    while (!stack.empty()) {
        Node cur = stack.back();
        stack.pop_back();
        deepest = std::max(deepest, cur.level);
        double h = std::ldexp(1.0, -cur.level);
        double x0 = cur.ix * h, x1 = x0 + h;
        double y0 = cur.iy * h, y1 = y0 + h;
        bool is_diag = (cur.ix + cur.iy == (1 << cur.level) - 1);

        auto [gb, gapb] = eval_2d(Iv{x0, x1}, Iv{y0, y1});
        double g_lo = 0.0, gap_lo = 0.0;
        if (is_diag) {
            auto [gc, gapc] = eval_2d(Iv{x0, x0}, Iv{y0, y0});
            if (gc.f0.hi <= 0.0 || gapc.f0.hi <= 0.0) {
                fail("pointwise violation at corner");
            }
            auto tri_lo = [&](const Jet2D& jc, const Jet2D& jb) -> double {
                Iv fx_h = jc.fx * Iv{h, h};
                Iv fy_h = jc.fy * Iv{h, h};
                double lin = std::min({0.0, fx_h.lo, fy_h.lo});
                std::fesetround(FE_UPWARD);
                volatile double h_v = h;
                double h2 = h_v * h_v;
                double q_err = (0.5 * iv_abs_hi(jb.fxx) + 0.25 * iv_abs_hi(jb.fxy) + 0.5 * iv_abs_hi(jb.fyy)) * h2;
                std::fesetround(FE_DOWNWARD);
                volatile double base = jc.f0.lo;
                return (base + lin) - q_err;
            };
            g_lo = tri_lo(gc, gb);
            gap_lo = tri_lo(gapc, gapb);
        } else {
            double r = 0.5 * h;
            double cx = x0 + r, cy = y0 + r;
            auto [gc, gapc] = eval_2d(Iv{cx, cx}, Iv{cy, cy});
            if (gc.f0.hi <= 0.0 || gapc.f0.hi <= 0.0) {
                fail("pointwise violation at box center");
            }
            auto sq_lo = [&](const Jet2D& jc, const Jet2D& jb) -> double {
                std::fesetround(FE_UPWARD);
                volatile double r_v = r;
                double r2 = r_v * r_v;
                double lin_err = (iv_abs_hi(jc.fx) + iv_abs_hi(jc.fy)) * r_v;
                double q_err = (0.5 * iv_abs_hi(jb.fxx) + iv_abs_hi(jb.fxy) + 0.5 * iv_abs_hi(jb.fyy)) * r2;
                double tot_err = lin_err + q_err;
                std::fesetround(FE_DOWNWARD);
                return jc.f0.lo - tot_err;
            };
            g_lo = sq_lo(gc, gb);
            gap_lo = sq_lo(gapc, gapb);
        }

        if (g_lo > 0.0 && gap_lo > 0.0) {
            ++leaves;
            min_g_lo = std::min(min_g_lo, g_lo);
            min_gap_lo = std::min(min_gap_lo, gap_lo);
        } else {
            if (cur.level >= max_depth) {
                fail("unclosed box at max_depth");
            }
            int lim = (1 << (cur.level + 1)) - 1;
            for (int dx = 0; dx <= 1; ++dx) {
                for (int dy = 0; dy <= 1; ++dy) {
                    int nix = (cur.ix << 1) + dx;
                    int niy = (cur.iy << 1) + dy;
                    if (nix <= niy && nix + niy <= lim) {
                        stack.push_back({cur.level + 1, nix, niy});
                    }
                }
            }
        }
    }

    std::fesetround(FE_TONEAREST);
    std::cout << std::scientific << std::setprecision(6)
              << "CPP CERTIFIED: SubsimplexDefect(N=" << spec.N << ", m=1) >= "
              << g_num << "/" << g_den
              << " | leaves=" << leaves
              << " max_depth=" << deepest
              << " min_G_lo=" << min_g_lo
              << " min_Gap_lo=" << min_gap_lo << "\n";
    return 0;
}
