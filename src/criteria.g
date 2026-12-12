#############################################################################
##
##  criteria.g -- GAP implementations of the divisor criteria of the paper
##
##  All functions operate on a multiplication table  T : n x n  (positions
##  1..n).  Zero element, if present, is located by ZeroIndex.
##
##  (BIP)  Thm 2.2 : bipartite path consistency
##  (DCR)  Thm 2.3 : directed-cycle regularity (Rees coordinates)
##  (C1)   Thm 3.1 : endpoint consistency on D(Q)
##  (C2)   Thm 3.5 : aperiodicity of the idempotent-generated core
##  (C3)   Thm 3.5 : free-product path consistency (single SCC)
##
##  Walk bounds are small on purpose: on the host semigroups of the paper the
##  shortest counter-examples have length <= 3, and the exhaustive check is
##  used as a regression test, not as a proof.
##
#############################################################################

TableOfSemigroup := function(S)
    local els, n, T, a, b;
    els := AsList(S);
    n := Length(els);
    T := List([1..n], i -> [1..n]);
    for a in [1..n] do
        for b in [1..n] do
            T[a][b] := Position(els, els[a] * els[b]);
        od;
    od;
    return T;
end;

ProdT := function(T, w)
    local r, x;
    r := w[1];
    for x in w{[2..Length(w)]} do
        r := T[r][x];
    od;
    return r;
end;

ZeroIndex := function(T)
    local n, z, a;
    n := Length(T);
    for z in [1..n] do
        if ForAll([1..n], a -> T[z][a] = z and T[a][z] = z) then
            return z;
        fi;
    od;
    return fail;
end;

OmegaIndex := function(T, x)
    local n, cur, i;
    n := Length(T);
    cur := x;
    for i in [1..2 * n + 5] do
        if T[cur][cur] = cur then
            return cur;
        fi;
        cur := T[cur][x];
    od;
    Error("no idempotent power");
end;

WalksT := function(T, maxlen)
    local n, z, out, ext, w, y;
    n := Length(T);
    z := ZeroIndex(T);
    out := [];
    ext := function(w)
        local y, last;
        Add(out, ShallowCopy(w));
        if Length(w) < maxlen then
            last := w[Length(w)];
            for y in [1..n] do
                if y <> z and T[last][y] <> z then
                    ext(Concatenation(w, [y]));
                fi;
            od;
        fi;
    end;
    for y in [1..n] do
        if y <> z then
            ext([y]);
        fi;
    od;
    return out;
end;

# (C1) endpoint consistency
IsC1T := function(T, maxlen)
    local W, pairs, w, key, v, vals;
    W := WalksT(T, maxlen);
    pairs := [];
    for w in W do
        key := [w[1], w[Length(w)]];
        vals := Filtered(pairs, p -> p[1] = key);
        if IsEmpty(vals) then
            Add(pairs, [key, [ProdT(T, w)]]);
        else
            AddSet(vals[1][2], ProdT(T, w));
        fi;
    od;
    return ForAll(pairs, p -> Length(p[2]) = 1);
end;

# (C2) aperiodicity of the idempotent-generated core
IsC2T := function(T, depth)
    local n, z, idem, core, front, nxt, a, b, u, u2;
    n := Length(T);
    z := ZeroIndex(T);
    idem := Filtered([1..n], i -> i <> z and T[i][i] = i);
    core := ShallowCopy(idem);
    front := ShallowCopy(idem);
    for a in [1..depth - 1] do
        nxt := [];
        for a in front do
            for b in idem do
                if T[a][b] <> z then
                    AddSet(nxt, T[a][b]);
                fi;
            od;
        od;
        front := Difference(nxt, core);
        UniteSet(core, nxt);
        if IsEmpty(front) then
            break;
        fi;
    od;
    for u in core do
        u2 := T[u][u];
        if u2 <> T[u2][u] then
            return false;
        fi;
    od;
    return true;
end;

# (C3) single-SCC free-product consistency
IsC3T := function(T, maxlen)
    local W, w1, w2, eL, eR, p1, p2;
    W := WalksT(T, maxlen);
    for w1 in W do
        for w2 in W do
            if w1 <> w2 and w1[1] = w2[1] and w1[Length(w1)] = w2[Length(w2)] then
                eL := OmegaIndex(T, w1[1]);
                eR := OmegaIndex(T, w1[Length(w1)]);
                p1 := ProdT(T, w1);
                p2 := ProdT(T, w2);
                if T[eL][T[p1][eR]] = T[eL][T[p2][eR]] and p1 <> p2 then
                    return false;
                fi;
            fi;
        od;
    od;
    return true;
end;

# (BIP) bipartite path consistency
IsBipT := function(T)
    local n, z, a, b, left, right;
    n := Length(T);
    z := ZeroIndex(T);
    for a in [1..n] do
        for b in [a + 1..n] do
            if a <> z and b <> z then
                left := ForAny([1..n], v -> v <> z and T[v][a] = T[v][b] and T[v][a] <> z);
                right := ForAny([1..n], u -> u <> z and T[a][u] = T[b][u] and T[a][u] <> z);
                if left and right then
                    return false;
                fi;
            fi;
        od;
    od;
    return true;
end;

# (DCR) directed-cycle regularity, for Rees/Brandt coordinates (i, g, l)
IsDCRRees := function(T, coords, maxlen)
    local n, z, ext, w, p, e, x, i, bad;
    n := Length(T);
    z := ZeroIndex(T);
    bad := false;
    ext := function(w)
        local p, e, i, x;
        if coords[w[Length(w)]][3] = coords[w[1]][1] then
            p := ProdT(T, w);
            if p = z then
                bad := true;
            else
                e := OmegaIndex(T, p);
                if T[e][p] <> p then
                    bad := true;
                else
                    i := coords[w[1]][1];
                    for x in [1..n] do
                        if x <> z then
                            if coords[x][1] = i and T[e][x] <> x then bad := true; fi;
                            if coords[x][3] = i and T[x][e] <> x then bad := true; fi;
                        fi;
                    od;
                fi;
            fi;
        fi;
        if Length(w) < maxlen then
            for x in [1..n] do
                if x <> z and coords[w[Length(w)]][3] = coords[x][1] then
                    ext(Concatenation(w, [x]));
                fi;
            od;
        fi;
    end;
    for x in [1..n] do
        if x <> z then ext([x]); fi;
    od;
    return not bad;
end;

#############################################################################
##  Rees semigroup  M^0(G; I, L; P)  as a table (for tests)
##  elements: 1 = zero, then (i, g, l) lexicographically
#############################################################################

ReesTable := function(g, rows, cols, P)
    local n, T, i, a, l, j, b, m, h;
    n := 1 + rows * g * cols;
    T := List([1..n], x -> List([1..n], y -> 1));
    for i in [0..rows - 1] do
        for a in [0..g - 1] do
            for l in [0..cols - 1] do
                for j in [0..rows - 1] do
                    for b in [0..g - 1] do
                        for m in [0..cols - 1] do
                            if P[l + 1][j + 1] = 1 then
                                T[2 + i * g * cols + a * cols + l]
                                 [2 + j * g * cols + b * cols + m] :=
                                    2 + i * g * cols + ((a + b) mod g) * cols + m;
                            fi;
                        od;
                    od;
                od;
            od;
        od;
    od;
    return T;
end;

TestCriteria := function()
    local B, P, R, ok;
    ok := true;
    B := ReesTable(1, 3, 3, [[1,0,0],[0,1,0],[0,0,1]]);   # B_3(1)
    if not IsBipT(B) then Print("B_3(1) fails BIP\n"); ok := false; fi;
    if not IsC1T(B, 3) then Print("B_3(1) fails C1\n"); ok := false; fi;
    if not IsC2T(B, 3) then Print("B_3(1) fails C2\n"); ok := false; fi;
    P := [[1,1,0],[0,1,1],[1,0,1]];
    R := ReesTable(2, 3, 3, P);                            # M^0(Z_2; 3,3; cycle)
    if not IsC2T(R, 3) then Print("M^0(Z_2) fails C2\n"); ok := false; fi;
    return ok;
end;

if not TestCriteria() then
    Print("CRITERIA SELF-TEST: FAIL\n");
else
    Print("CRITERIA SELF-TEST: PASS\n");
fi;
