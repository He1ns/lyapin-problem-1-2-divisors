#!/usr/bin/env python3
"""
verify_appendix_examples.py -- zero-dependency verification of Appendix A data.

Reads data/separating_examples.json and checks, on the recorded multiplication
tables:

  * associativity of every table;
  * M_1870: the four Appendix A.3 violation witnesses (endpoint consistency,
    DCR, zero-path closed chain, bipartite path consistency) and the printed
    equivalence classes of the Graham-Houghton graph;
  * M_1813: the 33-element host M^0(C_2; 4,4; P), the 8-element subsemigroup
    T = {0,2,18,20,21,22,29,30}, the listed products, and surjectivity /
    multiplicativity of the quotient map phi onto SmallSemigroup(5,1813);
  * M_5565 vs M_5566: idempotent vs nilpotent bridge element and the two
    colliding walks of D(Q);
  * M_6: the non-zero products va = vc = au = cu = x and the separation
    (a != c but a and c have the same left and right contexts).

Prints "ALL APPENDIX EXAMPLES VERIFIED: PASS" on success.
"""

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
        self.check_assoc()

    def mul(self, a, b):
        return self.m[a][b]

    def prod(self, walk):
        r = walk[0]
        for x in walk[1:]:
            r = self.m[r][x]
        return r

    def check_assoc(self):
        for a in range(self.n):
            for b in range(self.n):
                ab = self.m[a][b]
                for c in range(self.n):
                    assert self.m[ab][c] == self.m[a][self.m[b][c]], \
                        "associativity fails in %s at (%d,%d,%d)" % (self.name, a, b, c)


def load():
    with open(DATA, encoding="utf-8") as f:
        return json.load(f)


def semi_from(js, key):
    s = js["semigroups"][key]
    return Semi(key, s["elements"], s["table"], s["zero"]), s


# --------------------------------------------------------------------------
# M_1870: the four witnesses of Appendix A.3
# --------------------------------------------------------------------------

def check_M1870(js):
    S, meta = semi_from(js, "M_1870")
    z = S.zero
    assert S.elements[z] == "4"

    # (1) non-zero products (products different from the zero element 4)
    nz = [(a, b, S.mul(a, b)) for a in range(S.n) for b in range(S.n) if S.mul(a, b) != z]
    got = sorted((S.elements[a], S.elements[b], S.elements[c]) for a, b, c in nz)
    want = sorted([("0", "2", "0"), ("1", "3", "1"), ("2", "1", "1"),
                   ("2", "2", "2"), ("3", "0", "0"), ("3", "3", "3")])
    assert got == want, "M_1870 non-zero products mismatch: %s" % (got,)

    # (2) D(Q) edges
    edges = sorted((S.elements[a], S.elements[b]) for a in range(S.n)
                   for b in range(S.n) if a != z and b != z and S.mul(a, b) != z)
    assert edges == [("0", "2"), ("1", "3"), ("2", "1"), ("2", "2"), ("3", "0"), ("3", "3")], edges

    e = S.elements
    # (3) endpoint consistency: walks (0) and (0,2,1,3,0) have the same endpoints
    w1 = [S.pos["0"]]
    w2 = [S.pos[x] for x in ["0", "2", "1", "3", "0"]]
    assert S.prod(w1) == S.pos["0"] and S.prod(w2) == z
    assert S.prod(w1) != S.prod(w2)

    # (4) DCR: closed walk (0,2,1) has product equal to the zero element
    assert S.prod([S.pos[x] for x in ["0", "2", "1"]]) == z

    # (5) zero-path closed chain (2,1,3,0,2) has product zero
    assert S.prod([S.pos[x] for x in ["2", "1", "3", "0", "2"]]) == z

    # (6) bipartite graph: R_x -- L_y iff x*y != 0 ; components as printed
    adj = {}

    def add(u, v):
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    for x in range(S.n):
        if x == z:
            continue
        for y in range(S.n):
            if y == z:
                continue
            if S.mul(x, y) != z:
                add(("R", S.elements[x]), ("L", S.elements[y]))
    seen, comps = set(), []
    for v in adj:
        if v in seen:
            continue
        stack, comp = [v], []
        seen.add(v)
        while stack:
            u = stack.pop()
            comp.append(u)
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        comps.append(sorted(comp))
    got = sorted(tuple(sorted("%s_%s" % (t, x) for t, x in c)) for c in comps)
    want = sorted([("L_1", "L_2", "R_0", "R_2"), ("L_0", "L_3", "R_1", "R_3")])
    assert got == [tuple(sorted(w)) for w in want], got

    # (7) the two witnesses are legal walks and share their endpoint vertices
    class_of = {v: i for i, c in enumerate(comps) for v in c}
    assert class_of[("R", "0")] == class_of[("L", "2")]
    assert class_of[("R", "2")] == class_of[("L", "1")]
    assert class_of[("R", "1")] == class_of[("L", "3")]
    assert class_of[("R", "3")] == class_of[("L", "0")]
    assert class_of[("L", "0")] == class_of[("R", "3")]
    assert class_of[("R", "0")] == class_of[("R", "2")]
    print("[PASS] M_1870: four witnesses + equivalence classes")


# --------------------------------------------------------------------------
# M_1813: host M^0(C_2; 4,4; P), subsemigroup T, quotient map phi
# --------------------------------------------------------------------------

def build_rees(p, rows, cols, group_order):
    """Elements: 0 plus triples (i,g,l); returns (elements, table, index map)."""
    elems = ["0"]
    idx = {"0": 0}
    for i in range(rows):
        for g in range(group_order):
            for l in range(cols):
                elems.append((i, g, l))
                idx[(i, g, l)] = 1 + i * group_order * cols + g * cols + l
    n = len(elems)
    tab = [["0"] * n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a == 0 or b == 0:
                tab[a][b] = "0"
            else:
                i1, g1, l1 = elems[a]
                i2, g2, l2 = elems[b]
                tab[a][b] = elems[idx[(i1, (g1 + g2) % group_order, l2)]] \
                    if p[l1][i2] == 1 else "0"
    return elems, tab, idx


def check_M1813(js):
    h = js["host_1813"]
    elems, table, idx = build_rees(h["P"], h["rows"], h["cols"], 2)
    assert len(elems) == h["host_order"] == 33

    # host is a semigroup (index arithmetic on the Rees coordinates)
    n = len(elems)
    m = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            m[a][b] = elems.index(table[a][b]) if table[a][b] != "0" else 0
    for a in range(n):
        for b in range(n):
            ab = m[a][b]
            for c in range(n):
                assert m[ab][c] == m[a][m[b][c]], "host not associative"

    # T is closed under multiplication
    T = h["T_indices"]
    Tset = set(T)
    for a in T:
        for b in T:
            assert m[a][b] in Tset, "T not closed: %d*%d=%d" % (a, b, m[a][b])

    # the listed products
    for a, b, c in h["T_products"]:
        assert m[a][b] == c, "T product %d*%d=%d != %d" % (a, b, m[a][b], c)

    # T element decoding matches the paper
    def decode(k):
        if k == 0:
            return "0_S"
        r = k - 1
        i, rest = divmod(r, 2 * 4)
        g, l = divmod(rest, 4)
        return (i, g, l)
    for k, s in zip(T, h["T_elements"]):
        if s == "0_S":
            assert k == 0
        else:
            want = tuple(int(t) for t in s.strip("()").split(","))
            assert decode(k) == want, (k, decode(k), want)

    # phi is surjective and multiplicative on T
    Q, _ = semi_from(js, "M_1813")
    phi = {int(k): Q.pos[v] for k, v in h["phi"].items()}
    assert set(phi.values()) == set(range(Q.n)), "phi not surjective"
    for a in T:
        for b in T:
            assert phi[m[a][b]] == Q.mul(phi[a], phi[b]), "phi not multiplicative at (%d,%d)" % (a, b)
    print("[PASS] M_1813: 33-element host, closed T, surjective homomorphism phi")


# --------------------------------------------------------------------------
# M_5565 / M_5566
# --------------------------------------------------------------------------

def check_5565_5566(js):
    A, _ = semi_from(js, "M_5565")
    B, _ = semi_from(js, "M_5566")
    x4 = A.pos["4"]
    assert A.mul(x4, x4) == x4, "5565: 4 should be idempotent"
    assert B.mul(B.pos["4"], B.pos["4"]) == B.zero, "5566: 4 should be nilpotent"

    # 5565: walks (4,0) and (4,3,0) have products 2 and 3
    w1 = [x4, A.pos["0"]]
    w2 = [x4, A.pos["3"], A.pos["0"]]
    assert A.prod(w1) == A.pos["2"] and A.prod(w2) == A.pos["3"]
    # 5566: walks (4,1) and (4,0,1) have products 3 and 2
    w3 = [B.pos["4"], B.pos["1"]]
    w4 = [B.pos["4"], B.pos["0"], B.pos["1"]]
    assert B.prod(w3) == B.pos["3"] and B.prod(w4) == B.pos["2"]
    print("[PASS] 5565/5566: idempotent vs nilpotent bridge, colliding walks")


# --------------------------------------------------------------------------
# M_6
# --------------------------------------------------------------------------

def check_M6(js):
    S, _ = semi_from(js, "M_6")
    P = S.pos
    for a, b, c in [("v", "a", "x"), ("v", "c", "x"), ("a", "u", "x"), ("c", "u", "x")]:
        assert S.mul(P[a], P[b]) == P[c]
    # no other non-zero products
    nz = {(S.elements[a], S.elements[b]) for a in range(S.n) for b in range(S.n)
          if S.mul(a, b) != S.zero}
    assert nz == {("v", "a"), ("v", "c"), ("a", "u"), ("c", "u")}, nz
    # separation: a != c but they have the same left and right contexts
    assert P["a"] != P["c"]
    assert S.mul(P["v"], P["a"]) == S.mul(P["v"], P["c"]) != S.zero
    assert S.mul(P["a"], P["u"]) == S.mul(P["c"], P["u"]) != S.zero
    print("[PASS] M_6: non-zero products and separation from D(B_comb)")


def check_data_files():
    import csv
    path = os.path.join(ROOT, "data", "counts_orders_1_to_6.csv")
    with open(path, encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    body = [r for r in rows if r["order"] != "TOTAL"]
    assert [int(r["order"]) for r in body] == [1, 2, 3, 4, 5, 6]
    total = [r for r in rows if r["order"] == "TOTAL"][0]
    assert int(total["total_classes"]) == 30767
    assert int(total["D_Bcomb"]) == 179 and int(total["D_B"]) == 315
    assert int(total["D_R01comb"]) == 783 and int(total["D_R01"]) == 1069
    s = sum(int(r["total_classes"]) for r in body)
    assert s == 30767, s
    for r in body:
        assert int(r["D_Bcomb"]) <= int(r["D_B"]) <= int(r["D_R01"])
        assert int(r["D_Bcomb"]) <= int(r["D_R01comb"]) <= int(r["D_R01"])
    row6 = [r for r in body if r["order"] == "6"][0]
    assert int(row6["D_R01"]) == 857, row6
    print("[PASS] counts_orders_1_to_6.csv: 1-6 orders consistent with Table 1")


def main():
    js = load()
    check_data_files()
    check_M1870(js)
    check_M1813(js)
    check_5565_5566(js)
    check_M6(js)
    print("ALL APPENDIX EXAMPLES VERIFIED: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
