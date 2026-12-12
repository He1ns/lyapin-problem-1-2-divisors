#############################################################################
##
##  verify_certificates.g  --  certificate checker for divisor identities
##
##  A certificate for  Q in D(K)  is
##      * a finite host  S in K  (here: a Rees semigroup M^0(G; I, L; P)),
##      * a subsemigroup  T <= S  given by its elements,
##      * a surjective homomorphism  phi : T -> Q.
##  The check performed here is exactly the one used in Appendix A.2:
##  T is closed under multiplication, phi is multiplicative on T and onto Q.
##
##  Run:
##      gap -q src/verify_certificates.g
##  Prints "ALL CERTIFICATES VERIFIED: PASS" and quits with 0 on success.
##
#############################################################################

LoadPackage("smallsemi");
LoadPackage("semigroups");

#############################################################################
##  Rees matrix semigroup  M^0(G; I, L; P)  on explicit tuples
##  elements: 0 (zero) and records [i, g, l]
#############################################################################

ReesMul := function(P, m, a, b)
    local i, g, l, j, h, mu;
    if a = 0 or b = 0 then
        return 0;
    fi;
    i := a[1]; g := a[2]; l := a[3];
    j := b[1]; h := b[2]; mu := b[3];
    if P[l + 1][j + 1] = 1 then
        return [i, (g + h) mod Length(P[1]), mu];
    fi;
    return 0;
end;

ReesProd := function(P, m, w)
    local r, x;
    r := w[1];
    for x in w{[2..Length(w)]} do
        r := ReesMul(P, m, r, x);
    od;
    return r;
end;

#############################################################################
##  Certificate check
#############################################################################

VerifyCertificate := function(P, m, T, phi, Qmul, Qzero, Qsize)
    local a, b, p, seen, img;
    # (1) T is closed under multiplication
    for a in T do
        for b in T do
            if not ReesMul(P, m, a, b) in T then
                Print("T is not closed: ", a, " * ", b, "\n");
                return false;
            fi;
        od;
    od;
    # (2) phi is a homomorphism on T
    for a in T do
        for b in T do
            p := ReesMul(P, m, a, b);
            if phi(p) <> Qmul[phi(a) + 1][phi(b) + 1] then
                Print("phi is not multiplicative at ", a, " * ", b, "\n");
                return false;
            fi;
        od;
    od;
    # (3) phi is surjective
    img := Set(List(T, x -> phi(x)));
    if Length(img) <> Qsize then
        Print("phi is not surjective: image ", img, "\n");
        return false;
    fi;
    return true;
end;

#############################################################################
##  Appendix A.2:  SmallSemigroup(5,1813) as a quotient of an 8-element
##  subsemigroup of M^0(C_2; 4, 4; P)
#############################################################################

P1813 := [
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [1, 0, 0, 1]
];

# the 8 elements of T, in the order of the paper
T1813 := [
    0,
    [0, 0, 1],
    [2, 0, 1],
    [2, 0, 3],
    [2, 1, 0],
    [2, 1, 1],
    [3, 1, 0],
    [3, 1, 1]
];

# Multiplication table of SmallSemigroup(5,1813), zero element 4
M1813 := [
    [4, 3, 4, 4, 4],
    [4, 4, 4, 4, 4],
    [3, 3, 4, 4, 4],
    [4, 4, 4, 4, 4],
    [4, 4, 4, 4, 4]
];

# phi: T -> Q, given by the paper's mapping
phi := function(x)
    if x = 0 then return 4;
    elif x = [0, 0, 1] then return 1;
    elif x = [2, 0, 1] then return 3;
    elif x = [2, 0, 3] then return 2;
    elif x = [2, 1, 0] then return 3;
    elif x = [2, 1, 1] then return 4;
    elif x = [3, 1, 0] then return 0;
    elif x = [3, 1, 1] then return 3;
    fi;
    Error("phi is not defined on ", x);
end;

ok1813 := VerifyCertificate(P1813, 2, T1813, phi, M1813, 4, 5);

if ok1813 then
    Print("M_1813 certificate: PASS\n");
else
    Print("M_1813 certificate: FAIL\n");
fi;

# extra: the five non-zero products of T listed in Appendix A.2
for p in [[[2, 0, 3], [0, 0, 1], [2, 0, 1]],
          [[2, 0, 3], [3, 1, 0], [2, 1, 0]],
          [[2, 0, 3], [3, 1, 1], [2, 1, 1]],
          [[2, 1, 0], [0, 0, 1], [2, 1, 1]],
          [[3, 1, 0], [0, 0, 1], [3, 1, 1]]] do
    if ReesMul(P1813, 2, p[1], p[2]) <> p[3] then
        Print("product mismatch: ", p, " -> ", ReesMul(P1813, 2, p[1], p[2]), "\n");
        ok1813 := false;
    fi;
od;

if ok1813 then
    Print("ALL CERTIFICATES VERIFIED: PASS\n");
else
    Print("ALL CERTIFICATES VERIFIED: FAIL\n");
fi;

if ok1813 then
    QUIT_GAP(0);
else
    QUIT_GAP(1);
fi;
