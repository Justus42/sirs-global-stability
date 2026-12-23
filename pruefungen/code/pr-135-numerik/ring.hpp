// Ring of n pairs (M, C); C of pair j-1 infects M of pair j, M of pair j infects C of pair j.
// State per pair: x_M, y_M, z_M, x_C, y_C, z_C, each divided by a fixed scale (close to its equilibrium value).
// Scaling by constants changes nothing in the model; the scales are ordinary numbers, not assumed exact.
#pragma once
#include <quadmath.h>

#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

typedef __float128 quad;

template <class T> T parse(const std::string &s);
template <> inline double parse<double>(const std::string &s) { return strtod(s.c_str(), nullptr); }
template <> inline quad parse<quad>(const std::string &s) { return strtoflt128(s.c_str(), nullptr); }

template <class T> struct City {
    // x' = in - (a + f phi) x + b z ;  y' = s x phi - r y ;  z' = g y - e z   (scaled variables)
    T a, in, b, f, s, r, g, e;
};

template <class T> struct Ring {
    int n;
    City<T> M, C;
    T scale[6];
};

// File format (written by make_params.py): "name decimal" per line, raw rates as decimals.
template <class T> Ring<T> read_ring(const char *path) {
    std::ifstream in(path);
    if (!in) { fprintf(stderr, "cannot open %s\n", path); exit(1); }
    std::map<std::string, std::string> v;
    std::string k, s;
    while (in >> k >> s) v[k] = s;
    auto get = [&](const std::string &key) {
        if (!v.count(key)) { fprintf(stderr, "missing %s\n", key.c_str()); exit(1); }
        return parse<T>(v[key]);
    };
    Ring<T> R;
    R.n = atoi(v["n"].c_str());
    const char *nm[6] = {"sxM", "syM", "szM", "sxC", "syC", "szC"};
    for (int i = 0; i < 6; i++) R.scale[i] = get(nm[i]);
    T *S = R.scale;
    auto city = [&](const std::string &c, T W, T sx, T sy, T sz, T sphi) {
        City<T> q;
        T muS = get("muS" + c), g = get("gamma" + c), d = get("delta" + c);
        q.a = muS;
        q.in = muS / sx;
        q.b = d * sz / sx;
        q.f = W * sphi;
        q.s = W * sphi * sx / sy;
        q.r = g + get("muI" + c);
        q.g = g * sy / sz;
        q.e = d + get("muR" + c);
        return q;
    };
    R.M = city("M", get("wM"), S[0], S[1], S[2], S[4]);
    R.C = city("C", get("wC"), S[3], S[4], S[5], S[1]);
    return R;
}

template <class T> std::vector<T> read_state(const char *path, int len) {
    std::ifstream in(path);
    std::vector<T> x;
    std::string s;
    while (in >> s) x.push_back(parse<T>(s));
    if ((int)x.size() != len) { fprintf(stderr, "bad state file %s\n", path); exit(1); }
    return x;
}
inline void put(FILE *f, double v) { fprintf(f, "%.17g\n", v); }
inline void put(FILE *f, quad v) {
    char buf[64];
    quadmath_snprintf(buf, sizeof buf, "%.36Qg", v);
    fprintf(f, "%s\n", buf);
}
