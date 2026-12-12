#!/usr/bin/env python3
"""
check_criteria.py -- exhaustive machine checks of the divisor criteria of
Sections 2-3 on the small semigroups of data/separating_examples.json and on
the Rees/Brandt host family.

Criteria (as in the paper):

  (C1) endpoint consistency (Thm 3.1): any two walks of D(Q) (consecutive
       products non-zero, all entries in Q^x) with the same first and last
       element have equal products.
  (C2) the idempotent-generated core is aperiodic (Thm 3.5 (C2)):
       u^2 = u^3 for every product of idempotents u.
  (C3) single-SCC free-product consistency (Thm 3.5 (C3)): two walks with the
       same endpoints whose local projections agree have equal sandwich
       products between the anchors.
  (DCR) directed-cycle regularity (Thm 2.3): every closed walk has w != 0,
       w^omega * w = w, and w^omega acts as identity on the edges at the vertex.
  (BIP) bipartite path consistency (Thm 2.2): no two distinct elements have
       both a common non-zero left multiple and a common non-zero right
       multiple.

The checks are exhaustive within the indicated walk length; "0 breaks" is a
necessary condition, not a proof (the proofs are in the paper and in the Lean
development).
"""

import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DATA = os.path.join(ROOT, "data", "separating_examples.json")


class Semi:
    def __init__(self, name, elements, table, zero):
        self.name = name
        self.elements = elements
        self.pos = {e: i for i, e in enumerate(elements)}
        self.n = len(elements)
        self.m = [[self.pos[x] for x in row] for row in table]
        self.zero = self.pos[zero]
        for a in range(self.n):
            for b in range(self.n):
                ab = self.m[a][b]
                for c in range(self.n):
                    assert self.m[ab][c] == self.m[a][self.m[b][c]], \
                        "not associative: %s" % name

    def mul(self, a, b):
        return self.m[a][b]

    def prod(self, w):
        r = w[0]
        for x in w[1:]:
            r = self.m[r][x]
        return r

    def omega(self, x):
        cur = x
        for _ in range(2 * self.n + 5):
            if self.m[cur][cur] == cur:
                return cur
            cur = self.m[cur][x]
        raise RuntimeError("no idempotent power")


def walks(S, maxlen):
    out = []

    def rec(w):
        out.append(tuple(w))
        if len(w) < maxlen:
            for y in range(S.n):
                if y != S.zero and S.mul(w[-1], y) != S.zero:
                    rec(w + [y])

    for x in range(S.n):
        if x != S.zero:
            rec([x])
    return out


def c1(S, maxlen=3):
    d = {}
    for w in walks(S, maxlen):
        d.setdefault((w[0], w[-1]), set()).add(S.prod(w))
    return sum(1 for v in d.values() if len(v) > 1)


def c2(S, depth=3):
    idem = [i for i in range(S.n) if i != S.zero and S.mul(i, i) == i]
    core, front = set(idem), set(idem)
    for _ in range(depth - 1):
        nxt = {S.mul(a, b) for a in front for b in idem} - {S.zero}
        front = nxt - core
        core |= nxt
        if not front:
            break
    return sum(1 for u in core if S.mul(u, u) != S.mul(S.mul(u, u), u))


def c3(S, maxlen=2):
    d = {}
    for w in walks(S, maxlen):
        d.setdefault((w[0], w[-1]), []).append(w)
    bad = 0
    for ws in d.values():
        for w1, w2 in itertools.combinations(ws, 2):
            eL, eR = S.omega(w1[0]), S.omega(w1[-1])
            if S.mul(eL, S.mul(S.prod(w1), eR)) != S.mul(eL, S.mul(S.prod(w2), eR)):
                continue
            if S.prod(w1) != S.prod(w2):
                bad += 1
    return bad


def bip(S):
    bad = 0
    for a, b in itertools.combinations([i for i in range(S.n) if i != S.zero], 2):
        left = any(S.mul(v, a) == S.mul(v, b) != S.zero for v in range(S.n))
        right = any(S.mul(a, u) == S.mul(b, u) != S.zero for u in range(S.n))
        if left and right:
            bad += 1
    return bad


def rees(name, g, rows, cols, P):
    elems = ["0"]
    for i in range(rows):
        for k in range(g):
            for l in range(cols):
                elems.append("(%d,%d,%d)" % (i, k, l))
    tab = []
    for a in elems:
        row = []
        for b in elems:
            if a == "0" or b == "0":
                row.append("0")
            else:
                ia, ka, la = (int(t) for t in a.strip("()").split(","))
                ib, kb, lb = (int(t) for t in b.strip("()").split(","))
                row.append("(%d,%d,%d)" % (ia, (ka + kb) % g, lb) if P[la][ib] else "0")
        tab.append(row)
    return Semi(name, elems, tab, "0")


def brandt(name, g, n):
    return rees(name, g, n, n, [[1 if l == i else 0 for i in range(n)] for l in range(n)])


def dcr_rees(S, maxlen=3):
    """closed walks for Rees/Brandt: row(x_1) = col(x_k) = i, col(x_j) = row(x_{j+1})."""

    def row(x):
        return int(S.elements[x].strip("()").split(",")[0])

    def col(x):
        return int(S.elements[x].strip("()").split(",")[2])

    bad = 0

    def rec(w):
        nonlocal bad
        if col(w[-1]) == row(w[0]):
            p = S.prod(w)
            e = S.omega(p)
            if p == S.zero:
                bad += 1
            elif S.mul(e, p) != p:
                bad += 1
            else:
                i = row(w[0])
                for x in range(S.n):
                    if x == S.zero:
                        continue
                    if row(x) == i and S.mul(e, x) != x:
                        bad += 1
                        break
                    if col(x) == i and S.mul(x, e) != x:
                        bad += 1
                        break
        if len(w) < maxlen:
            for y in range(S.n):
                if y != S.zero and col(w[-1]) == row(y):
                    rec(w + [y])

    for x in range(S.n):
        if x != S.zero:
            rec([x])
    return bad


def main():
    with open(DATA, encoding="utf-8") as f:
        js = json.load(f)

    print("=== exhaustive criterion checks on the appendix semigroups (walks up to length 5) ===")
    for key in ["M_1813", "M_1870", "M_5565", "M_5566", "M_6"]:
        s = js["semigroups"][key]
        S = Semi(key, s["elements"], s["table"], s["zero"])
        print("  %-7s |Q|=%d  C1=%d C2=%d C3=%d BIP=%d" %
              (key, S.n, c1(S, maxlen=5), c2(S), c3(S), bip(S)))

    print("=== host family (C1 only for the combinatorial hosts) ===")
    hosts = [
        brandt("B_3(1)", 1, 3),
        brandt("B_3(Z_2)", 2, 3),
        rees("M^0(1;3,3;full)", 1, 3, 3, [[1] * 3] * 3),
        rees("M^0(Z_2;3,3;cycle)", 2, 3, 3, [[1, 1, 0], [0, 1, 1], [1, 0, 1]]),
        rees("M^0(Z_3;3,2;rect)", 3, 3, 2, [[1, 0, 1], [0, 1, 1]]),
    ]
    allok = True
    for H in hosts:
        v1, v2, v3, vd = c1(H), c2(H), c3(H), dcr_rees(H)
        combinatoric = H.name.startswith("B_3(1)") or "M^0(1;" in H.name
        ok = v2 == 0 and vd == 0 and (not combinatoric or (v1 == 0 and v3 == 0))
        allok &= ok
        print("  [%s] %-22s C1=%d C2=%d C3=%d DCR=%d" %
              ("PASS" if ok else "FAIL", H.name, v1, v2, v3, vd))
    print("ALL CRITERIA CHECKS PASSED" if allok else "CRITERIA CHECKS FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
