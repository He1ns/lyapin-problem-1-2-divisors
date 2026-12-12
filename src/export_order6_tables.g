LoadPackage("smallsemi");
LoadPackage("semigroups");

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

IsIsoToOpp := function(T)
    local n, p, a, b, ok;
    n := Length(T);
    for p in PermutationsList([1..n]) do
        ok := true;
        for a in [1..n] do
            for b in [1..n] do
                if p[T[a][b]] <> T[p[b]][p[a]] then ok := false; break; fi;
            od;
            if not ok then break; fi;
        od;
        if ok then return true; fi;
    od;
    return false;
end;

out := OutputTextFile("data/order6_tables.txt", false);
for id in [1..Length(AllSmallSemigroups(6))] do
    S := SmallSemigroup(6, id);
    T := TableOfSemigroup(S);
    w := 1; if not IsIsoToOpp(T) then w := 2; fi;
    WriteAll(out, Concatenation(String(id), " ", String(w), " ",
        JoinStringsWithSeparator(List(Flat(T), String), " "), "\n"));
od;
CloseStream(out);
Print("exported\n");
QUIT;
