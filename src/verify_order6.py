#!/usr/bin/env python3
"""
verify_order6.py -- independent (Python) recomputation of the order-6 counts.

Reads data/order6_tables.txt (exported from Smallsemi/GAP: lines
"id weight [ [ ... ] ]") and evaluates the four criteria with algorithms
written independently of the GAP ones:

  * path consistency (Thm 2.2)  -- BFS over (start class, element, product);
  * DCR (Thm 2.3)               -- BFS over (start class, element, product);
  * endpoint consistency (3.1)  -- BFS over (first element, element, product);
  * closed-walk regularity (C1) -- same state space, closure x_k*x_1 != 0;
  * aperiodicity of <E(Q)> (C2) -- closure of idempotent products;
  * zero-free cases: rectangular band / group / rectangular group.

Usage: python src/verify_order6.py [path-to-tables]
"""

import ast
import sys

ZERO = None  # per semigroup


def zero_index(m):
    n = len(m)
    for z in range(n):
        if all(m[z][a] == z and m[a][z] == z for a in range(n)):
            return z
    return None


def formal_classes(m, z):
    """Union-find over R_x and L_y with R_x ~ L_y iff x*y != 0."""
    n = len(m)
    par = list(range(2 * n))

    def find(v):
        while par[v] != v:
            par[v] = par[par[v]]
            v = par[v]
        return v

    def union(u, v):
        u, v = find(u), find(v)
        if u != v:
            par[u] = v

    for x in range(n):
        if x == z:
            continue
        for y in range(n):
            if y != z and m[x][y] != z:
                union(n + x, y)
    cls = {}
    out = []
    for x in range(n):
        if x == z:
            out.append((0, 0))
        else:
            l, r = find(x), find(n + x)
            if l not in cls:
                cls[l] = len(cls) + 1
            if r not in cls:
                cls[r] = len(cls) + 1
            out.append((cls[l], 0, cls[r]))
    return out


def walk_states(m, z):
    """All states (first, last, product) reachable by walks of D(Q)."""
    n = len(m)
    seen = set()
    stack = []
    for x in range(n):
        if x != z:
            st = (x, x, x)
            seen.add(st)
            stack.append(st)
    res = []
    while stack:
        st = stack.pop()
        res.append(st)
        last, p = st[1], st[2]
        for y in range(n):
            if y != z and m[last][y] != z:
                np = m[p][y]
                ns = (st[0], y, np)
                if ns not in seen:
                    seen.add(ns)
                    stack.append(ns)
    return res


def omega(m, x):
    cur = x
    for _ in range(2 * len(m) + 5):
        if m[cur][cur] == cur:
            return cur
        cur = m[cur][x]
    raise RuntimeError("no idempotent power")


def endpoint_consistent(m, z):
    d = {}
    for x1, last, p in walk_states(m, z):
        key = (x1, last)
        if key in d:
            if d[key] != p:
                return False
        else:
            d[key] = p
    return True


def closed_regular(m, z):
    for x1, last, p in walk_states(m, z):
        if m[last][x1] == z:
            continue
        e = omega(m, p)
        if m[e][p] != p or m[e][x1] != x1 or m[last][e] != last:
            return False
    return True


def c2(m, z):
    n = len(m)
    idem = [i for i in range(n) if i != z and m[i][i] == i]
    core = set(idem)
    front = set(idem)
    while front:
        nxt = set()
        for a in front:
            for b in idem:
                if m[a][b] != z:
                    nxt.add(m[a][b])
        front = nxt - core
        core |= nxt
    return all(m[u][u] == m[m[u][u]][u] for u in core)


def path_consistent(m, z, coords):
    n = len(m)
    seen = set()
    stack = []
    for x in range(n):
        if x != z:
            st = (coords[x][0], x, x)
            seen.add(st)
            stack.append(st)
    prods = {}
    while stack:
        st = stack.pop()
        sc, last, p = st
        key = (sc, coords[last][2])
        if key in prods:
            if prods[key] != p:
                return False
        else:
            prods[key] = p
        for y in range(n):
            if y != z and m[last][y] != z:
                np = m[p][y]
                ns = (sc, y, np)
                if ns not in seen:
                    seen.add(ns)
                    stack.append(ns)
    return True


def dcr(m, z, coords):
    n = len(m)
    seen = set()
    stack = []
    for x in range(n):
        if x != z:
            st = (coords[x][0], x, x)
            seen.add(st)
            stack.append(st)
    while stack:
        sc, last, p = stack.pop()
        if coords[last][2] == sc:
            if p == z:
                return False
            e = omega(m, p)
            if m[e][p] != p:
                return False
            for x in range(n):
                if x != z and coords[x][0] == sc and m[e][x] != x:
                    return False
                if x != z and coords[x][2] == sc and m[x][e] != x:
                    return False
        for y in range(n):
            if y != z and m[last][y] != z:
                np = m[p][y]
                ns = (sc, y, np)
                if ns not in seen:
                    seen.add(ns)
                    stack.append(ns)
    return True


def rect_band(m):
    n = len(m)
    return all(m[a][a] == a and all(m[m[a][b]][a] == a for b in range(n)) for a in range(n))


def group_like(m):
    n = len(m)
    for e in range(n):
        if all(m[e][a] == a and m[a][e] == a for a in range(n)):
            return all(any(m[a][b] == e and m[b][a] == e for b in range(n)) for a in range(n))
    return False


def rect_group(m):
    n = len(m)
    for x in range(n):
        ex = omega(m, x)
        if m[ex][x] != x:
            return False
        for y in range(n):
            ey = omega(m, y)
            if m[ex][m[ey][ex]] != ex:
                return False
    return True


def main(path):
    tot = [0, 0, 0, 0, 0, 0]
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            nums = [int(t) for t in line.split()]
            if len(nums) < 38:
                continue
            cid, w = nums[0], nums[1]
            flat = nums[2:]
            n = 6
            # GAP tables are 1-based; convert to 0-based indices
            m = [[v - 1 for v in flat[i * n:(i + 1) * n]] for i in range(n)]
            z = zero_index(m)
            coords = formal_classes(m, z) if z is not None else None
            if z is None:
                bcomb = False
                b = group_like(m)
                rcomb = rect_band(m)
                r01 = rect_group(m)
            else:
                bcomb = path_consistent(m, z, coords)
                b = dcr(m, z, coords)
                rcomb = endpoint_consistent(m, z)
                r01 = closed_regular(m, z) and c2(m, z)
            tot[0] += w
            if bcomb: tot[1] += w
            if b: tot[2] += w
            if rcomb: tot[3] += w
            if r01: tot[4] += w
    print("weighted totals: classes=%d Bcomb=%d B=%d R01comb=%d R01=%d" %
          (tot[0], tot[1], tot[2], tot[3], tot[4]))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "data/order6_tables.txt")
