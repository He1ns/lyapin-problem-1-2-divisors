import Mathlib.Divisor.CoreTheorems
import Mathlib.Data.Fintype.Quotient

namespace DivisorCore

/-!
# Lemmas 3.2 and 3.4: 0-1 Rees Regularization of Non-Trivial SCCs & GH Squeeze Lemma

Self-contained zero-sorry formalization of:

1. SCC decomposition of `D(Q)` (`DReach1`, `DSameSCC`, `DSCC`, `DNontrivSCC`, `DNnil`).
2. Lemma 3.2 (`lemma_3_2`): Every non-trivial SCC `J_α` under (C1) and (C2) admits a
   regular 0-1 Rees matrix representation `Rees0 I_α H_α Λ_α P_α ≃ J_α ∪ {z}`.
3. Lemma 3.4 (`gh_idem_dwalk`, `lemma_3_4_left`, `lemma_3_4_right`):
   Alternating-path idempotent `DWalk` factorization and left/right boundary squeezing
   in `GH(P_α)`.
-/

/-! ## Section 1. `DWalk` Helpers and SCC Decomposition of `D(Q)` -/

section DWalkSCC

variable {Q : Type} [Semigroup Q]

theorem DWalk.splitLast {z a b : Q} (w : DWalk z a b) :
    (a = b ∧ w.prod = b) ∨
      ∃ (c : Q) (hcb : c * b ≠ z) (w' : DWalk z a c), w.prod = w'.prod * b := by
  induction w with
  | single x _ => exact Or.inl ⟨rfl, rfl⟩
  | cons hx hxy rest ih =>
    rename_i x y w
    rcases ih with ⟨rfl, hr⟩ | ⟨c, hcb, w', hr⟩
    · exact Or.inr ⟨x, hxy, .single x hx, by simp [DWalk.prod, hr]⟩
    · exact Or.inr ⟨c, hcb, .cons hx hxy w', by simp [DWalk.prod, hr, mul_assoc]⟩

def DWalk.AllIdem {z a b : Q} : DWalk z a b → Prop
  | .single x _ => x * x = x
  | .cons (x := x) _ _ rest => x * x = x ∧ rest.AllIdem

theorem DWalk.allIdem_append {z a b c d : Q} {w1 : DWalk z a b} {w2 : DWalk z c d}
    (hbc : b * c ≠ z) (h1 : w1.AllIdem) (h2 : w2.AllIdem) :
    (w1.append hbc w2).AllIdem := by
  induction w1 with
  | single _ _ => exact ⟨h1, h2⟩
  | cons _ _ rest ih => exact ⟨h1.1, ih hbc h1.2⟩

/-- Non-empty directed reachability in `D(Q)` (at least one directed edge). -/
def DReach1 (z : Q) (x y : Qnz z) : Prop :=
  ∃ u : Qnz z, x.1 * u.1 ≠ z ∧ Nonempty (DWalk z u.1 y.1)

theorem DReach1.of_mul {z : Q} {x y : Qnz z} (h : x.1 * y.1 ≠ z) :
    DReach1 z x y :=
  ⟨y, h, ⟨.single y.1 y.2⟩⟩

theorem DReach1.trans {z : Q} {x y w : Qnz z}
    (h1 : DReach1 z x y) (h2 : DReach1 z y w) : DReach1 z x w := by
  rcases h1 with ⟨u, hxu, ⟨w1⟩⟩
  rcases h2 with ⟨v, hyv, ⟨w2⟩⟩
  exact ⟨u, hxu, ⟨w1.append hyv w2⟩⟩

theorem DReach1.of_dwalk_mul {z : Q} {a b : Qnz z} {c : Q}
    (w : DWalk z a.1 c) (hcb : c * b.1 ≠ z) : DReach1 z a b := by
  cases w with
  | single _ _ => exact DReach1.of_mul hcb
  | cons hx hay rest =>
    rename_i y
    exact ⟨⟨y, rest.fst_ne⟩, hay, ⟨rest.append hcb (.single b.1 b.2)⟩⟩

def DSameSCC (z : Q) (x y : Qnz z) : Prop :=
  x = y ∨ (DReach1 z x y ∧ DReach1 z y x)

def dSCCSetoid (z : Q) : Setoid (Qnz z) where
  r := DSameSCC z
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨h12, h21⟩
       · exact h2
       · rcases h2 with rfl | ⟨h23, h32⟩
         · exact Or.inr ⟨h12, h21⟩
         · exact Or.inr ⟨h12.trans h23, h32.trans h21⟩⟩

def DSCC (z : Q) : Type := Quotient (dSCCSetoid z)

def dSCCMk (z : Q) (x : Qnz z) : DSCC z :=
  Quotient.mk (dSCCSetoid z) x

theorem dSCCMk_eq_iff {z : Q} {x y : Qnz z} :
    dSCCMk z x = dSCCMk z y ↔ DSameSCC z x y :=
  Quotient.eq

abbrev DNontrivSCC (z : Q) :=
  { α : DSCC z // ∃ x : Qnz z, dSCCMk z x = α ∧ DReach1 z x x }

abbrev DNnil (z : Q) := { x : Qnz z // ¬ DReach1 z x x }

def InJ {z : Q} (α : DNontrivSCC z) (x : Qnz z) : Prop :=
  dSCCMk z x = α.1

theorem inJ_reach1 {z : Q} {α : DNontrivSCC z} {x y : Qnz z}
    (hx : InJ α x) (hy : InJ α y) : DReach1 z x y := by
  have hs : DSameSCC z x y := dSCCMk_eq_iff.mp (hx.trans hy.symm)
  rcases hs with rfl | ⟨hxy, _⟩
  · obtain ⟨x0, hx0, hloop⟩ := α.2
    have hs0 : DSameSCC z x x0 := dSCCMk_eq_iff.mp (hx.trans hx0.symm)
    rcases hs0 with rfl | ⟨h1, h2⟩
    · exact hloop
    · exact h1.trans h2
  · exact hxy

theorem inJ_of_between {z : Q} {α : DNontrivSCC z} {a b x : Qnz z}
    (ha : InJ α a) (hb : InJ α b) (hax : DReach1 z a x) (hxb : DReach1 z x b) :
    InJ α x := by
  have hba : DReach1 z b a := inJ_reach1 hb ha
  exact (dSCCMk_eq_iff.mpr (Or.inr ⟨hax, hxb.trans hba⟩)).symm.trans ha

end DWalkSCC

/-! ## Section 2. Lemma 3.2 Part 1: Closure, 0-Simplicity, and Unnormalized Rees Isomorphism -/

section ReesUnnormalized

variable {Q : Type} [Semigroup Q] [Fintype Q]

theorem exists_left_unit_inJ {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} {x : Qnz z} (hx : InJ α x) :
    ∃ e : Qnz z, InJ α e ∧ e.1 * e.1 = e.1 ∧ e.1 * x.1 = x.1 := by
  obtain ⟨u, hxu, ⟨w⟩⟩ := inJ_reach1 hx hx
  have hclosed : ∃ (c : Q) (hcx : c * x.1 ≠ z) (wc : DWalk z x.1 c), True := by
    rcases w.splitLast with ⟨hu, _⟩ | ⟨c, hcx, w', _⟩
    · exact ⟨x.1, hu ▸ hxu, .single x.1 x.2, trivial⟩
    · exact ⟨c, hcx, .cons x.2 hxu w', trivial⟩
  obtain ⟨c, hcx, wc, _⟩ := hclosed
  obtain ⟨_, _, hex, hce⟩ := hc1 wc hcx
  have he_ne : omegaPow wc.prod ≠ z := by
    intro h0
    rw [h0, (hz x.1).1] at hex
    exact x.2 hex.symm
  let e : Qnz z := ⟨omegaPow wc.prod, he_ne⟩
  have hce_ne : c * e.1 ≠ z := by
    rw [show c * e.1 = c from hce]
    exact wc.snd_ne
  have he_inJ : InJ α e :=
    inJ_of_between hx hx (DReach1.of_dwalk_mul wc hce_ne)
      (DReach1.of_mul (by rw [show e.1 * x.1 = x.1 from hex]; exact x.2))
  exact ⟨e, he_inJ, omegaPow_idem wc.prod, hex⟩

theorem exists_right_unit_inJ {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} {x : Qnz z} (hx : InJ α x) :
    ∃ f : Qnz z, InJ α f ∧ f.1 * f.1 = f.1 ∧ x.1 * f.1 = x.1 := by
  obtain ⟨u, hxu, ⟨w⟩⟩ := inJ_reach1 hx hx
  obtain ⟨_, _, hfu, hxf⟩ := hc1 w hxu
  have hf_ne : omegaPow w.prod ≠ z := by
    intro h0
    rw [h0, (hz x.1).2] at hxf
    exact x.2 hxf.symm
  let f : Qnz z := ⟨omegaPow w.prod, hf_ne⟩
  have hfu_ne : f.1 * u.1 ≠ z := by
    rw [show f.1 * u.1 = u.1 from hfu]
    exact u.2
  have hfx : DReach1 z f x := ⟨u, hfu_ne, ⟨w⟩⟩
  have hxf_ne : x.1 * f.1 ≠ z := by
    rw [show x.1 * f.1 = x.1 from hxf]
    exact x.2
  have hf_inJ : InJ α f :=
    inJ_of_between hx hx (DReach1.of_mul hxf_ne) hfx
  exact ⟨f, hf_inJ, omegaPow_idem w.prod, hxf⟩

theorem inJ_mul_closed {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} {x y : Qnz z} (hx : InJ α x) (hy : InJ α y)
    (hxy : x.1 * y.1 ≠ z) : InJ α ⟨x.1 * y.1, hxy⟩ := by
  obtain ⟨e, heJ, _, hex⟩ := exists_left_unit_inJ hz hc1 hx
  obtain ⟨f, hfJ, _, hyf⟩ := exists_right_unit_inJ hz hc1 hy
  have h1 : e.1 * (x.1 * y.1) ≠ z := by
    rw [← mul_assoc, hex]
    exact hxy
  have h2 : (x.1 * y.1) * f.1 ≠ z := by
    rw [mul_assoc, hyf]
    exact hxy
  exact inJ_of_between heJ hfJ (DReach1.of_mul h1) (DReach1.of_mul h2)

theorem inJ_dwalk_prod {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} {a b : Q} (w : DWalk z a b)
    (ha : InJ α ⟨a, w.fst_ne⟩) (hb : InJ α ⟨b, w.snd_ne⟩) (hw : w.prod ≠ z) :
    InJ α ⟨w.prod, hw⟩ := by
  induction w with
  | single x hx => exact ha
  | cons hx hxy rest ih =>
    rename_i x y d
    have hrest_ne : rest.prod ≠ z := by
      intro h0
      exact hw (by simp [DWalk.prod, h0, (hz x).2])
    have hy_inJ : InJ α ⟨y, rest.fst_ne⟩ := by
      have h1 : DReach1 z ⟨x, hx⟩ ⟨y, rest.fst_ne⟩ := DReach1.of_mul hxy
      obtain ⟨f, hfJ, _, hdf⟩ := exists_right_unit_inJ hz hc1 hb
      have h2 : DReach1 z ⟨y, rest.fst_ne⟩ f :=
        DReach1.of_dwalk_mul rest (by rw [hdf]; exact rest.snd_ne)
      exact inJ_of_between ha hfJ h1 h2
    exact inJ_mul_closed hz hc1 ha (ih hy_inJ hb hrest_ne) hw

theorem inJ_powS {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} {x : Qnz z} (hx : InJ α x) :
    ∀ (n : ℕ) (hn : powS x.1 n ≠ z), InJ α ⟨powS x.1 n, hn⟩
  | 0, _ => hx
  | n + 1, hn =>
    have hprev : powS x.1 n ≠ z := by
      intro h0
      exact hn (by simp [powS, h0, (hz x.1).1])
    inJ_mul_closed hz hc1 (inJ_powS hz hc1 hx n hprev) hx hn

theorem inJ_zero_simple {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} {a b : Qnz z} (ha : InJ α a) (hb : InJ α b) :
    ∃ (u v : Qnz z), InJ α u ∧ InJ α v ∧ u.1 * a.1 * v.1 = b.1 := by
  obtain ⟨u1, hbu1, ⟨w1⟩⟩ := inJ_reach1 hb ha
  obtain ⟨u2, hau2, ⟨w2⟩⟩ := inJ_reach1 ha hb
  -- Helper: split `wL = cons b hbu1 w1` as `r * a` with `r ∈ J_α` when `wL.prod ≠ z`.
  have split_wL : ∀ (hprod : (DWalk.cons b.2 hbu1 w1).prod ≠ z),
      ∃ r : Qnz z, InJ α r ∧ (DWalk.cons b.2 hbu1 w1).prod = r.1 * a.1 := by
    intro hprod
    rcases w1.splitLast with ⟨_, hw1⟩ | ⟨c, hca, w1', hw1⟩
    · exact ⟨b, hb, by simp [DWalk.prod, hw1]⟩
    · let wr : DWalk z b.1 c := .cons b.2 hbu1 w1'
      have hwr_prod : (DWalk.cons b.2 hbu1 w1).prod = wr.prod * a.1 := by
        simp [DWalk.prod, wr, hw1, mul_assoc]
      have hwr_ne : wr.prod ≠ z := by
        intro h0
        rw [h0, (hz a.1).1] at hwr_prod
        exact hprod hwr_prod
      have hc_inJ : InJ α ⟨c, wr.snd_ne⟩ :=
        inJ_of_between hb ha ⟨u1, hbu1, ⟨w1'⟩⟩ (DReach1.of_mul hca)
      exact ⟨⟨wr.prod, hwr_ne⟩, inJ_dwalk_prod hz hc1 wr hb hc_inJ hwr_ne, hwr_prod⟩
  rcases w2.splitLast with ⟨hu2, _⟩ | ⟨d, hdb, w2', _⟩
  · -- `u2 = b`, so `a * b ≠ z`
    have hab : a.1 * b.1 ≠ z := hu2 ▸ hau2
    let wL : DWalk z b.1 a.1 := .cons b.2 hbu1 w1
    obtain ⟨hwL_ne, _, heb, _⟩ := hc1 wL hab
    obtain ⟨r, hrJ, hwr⟩ := split_wL hwL_ne
    have hwL_inJ : InJ α ⟨wL.prod, hwL_ne⟩ := inJ_dwalk_prod hz hc1 wL hb ha hwL_ne
    change powS wL.prod (Classical.choose (exists_idempotent_pow wL.prod)) * b.1 = b.1 at heb
    generalize hidx : Classical.choose (exists_idempotent_pow wL.prod) = n at heb
    cases n with
    | zero =>
      rw [powS, hwr] at heb
      exact ⟨r, b, hrJ, hb, heb⟩
    | succ k =>
      rw [powS] at heb
      nth_rewrite 2 [hwr] at heb
      have hu_ne : powS wL.prod k * r.1 ≠ z := by
        intro h0
        have h1 : (powS wL.prod k * r.1) * a.1 * b.1 = z := by
          rw [h0, (hz a.1).1, (hz b.1).1]
        have h2 : powS wL.prod k * (r.1 * a.1) * b.1 = z := by
          simpa [mul_assoc] using h1
        rw [h2] at heb
        exact b.2 heb.symm
      have hk_ne : powS wL.prod k ≠ z := by
        intro h0
        exact hu_ne (by rw [h0, (hz r.1).1])
      have hu_inJ : InJ α ⟨powS wL.prod k * r.1, hu_ne⟩ :=
        inJ_mul_closed hz hc1 (inJ_powS hz hc1 hwL_inJ k hk_ne) hrJ hu_ne
      exact ⟨⟨powS wL.prod k * r.1, hu_ne⟩, b, hu_inJ, hb,
        by simpa [mul_assoc] using heb⟩
  · -- `w2` ends with edge `d → b`
    let wL : DWalk z b.1 a.1 := .cons b.2 hbu1 w1
    let w : DWalk z b.1 d := wL.append hau2 w2'
    obtain ⟨hw_ne, _, heb, _⟩ := hc1 w hdb
    have hw_eq : w.prod = wL.prod * w2'.prod := DWalk.prod_append wL hau2 w2'
    have hwL_ne : wL.prod ≠ z := by
      intro h0
      rw [h0, (hz _).1] at hw_eq
      exact hw_ne hw_eq
    have hw2'_ne : w2'.prod ≠ z := by
      intro h0
      rw [h0, (hz _).2] at hw_eq
      exact hw_ne hw_eq
    obtain ⟨r, hrJ, hwr⟩ := split_wL hwL_ne
    have hd_inJ : InJ α ⟨d, w2'.snd_ne⟩ :=
      inJ_of_between ha hb ⟨u2, hau2, ⟨w2'⟩⟩ (DReach1.of_mul hdb)
    have hu2_inJ : InJ α u2 :=
      inJ_of_between ha hb (DReach1.of_mul hau2) (DReach1.of_dwalk_mul w2' hdb)
    have hw2'_inJ : InJ α ⟨w2'.prod, hw2'_ne⟩ :=
      inJ_dwalk_prod hz hc1 w2' hu2_inJ hd_inJ hw2'_ne
    have hw_inJ : InJ α ⟨w.prod, hw_ne⟩ :=
      inJ_dwalk_prod hz hc1 w hb hd_inJ hw_ne
    have hv_ne : w2'.prod * b.1 ≠ z := by
      intro h0
      have h1 : w.prod * b.1 = z := by
        rw [hw_eq, mul_assoc, h0, (hz _).2]
      have hpow : ∀ m : ℕ, powS w.prod m * b.1 = z := by
        intro m
        induction m with
        | zero => exact h1
        | succ m _ => rw [powS, mul_assoc, h1, (hz _).2]
      have h2 : omegaPow w.prod * b.1 = z := hpow _
      rw [heb] at h2
      exact b.2 h2
    have hv_inJ : InJ α ⟨w2'.prod * b.1, hv_ne⟩ :=
      inJ_mul_closed hz hc1 hw2'_inJ hb hv_ne
    change powS w.prod (Classical.choose (exists_idempotent_pow w.prod)) * b.1 = b.1 at heb
    generalize hidx : Classical.choose (exists_idempotent_pow w.prod) = n at heb
    cases n with
    | zero =>
      rw [powS, hw_eq, hwr, mul_assoc, mul_assoc, ← mul_assoc r.1 a.1] at heb
      exact ⟨r, ⟨w2'.prod * b.1, hv_ne⟩, hrJ, hv_inJ, heb⟩
    | succ k =>
      have heq' : (powS w.prod k * r.1) * a.1 * (w2'.prod * b.1) = b.1 := by
        calc (powS w.prod k * r.1) * a.1 * (w2'.prod * b.1)
            = (powS w.prod k * (r.1 * a.1 * w2'.prod)) * b.1 := by simp only [mul_assoc]
          _ = (powS w.prod k * w.prod) * b.1 := by rw [hw_eq, hwr]
          _ = b.1 := heb
      have hu_ne : powS w.prod k * r.1 ≠ z := by
        intro h0
        rw [h0, (hz a.1).1, (hz _).1] at heq'
        exact b.2 heq'.symm
      have hk_ne : powS w.prod k ≠ z := by
        intro h0
        exact hu_ne (by rw [h0, (hz r.1).1])
      have hu_inJ : InJ α ⟨powS w.prod k * r.1, hu_ne⟩ :=
        inJ_mul_closed hz hc1 (inJ_powS hz hc1 hw_inJ k hk_ne) hrJ hu_ne
      exact ⟨⟨powS w.prod k * r.1, hu_ne⟩, ⟨w2'.prod * b.1, hv_ne⟩,
        hu_inJ, hv_inJ, heq'⟩

/-- Base idempotent `e0` in a non-trivial SCC `α`. -/
noncomputable def baseIdem {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) : Qnz z :=
  Classical.choose (exists_left_unit_inJ hz hc1 (Classical.choose_spec α.2).1)

theorem baseIdem_spec {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) :
    InJ α (baseIdem hz hc1 α) ∧
      (baseIdem hz hc1 α).1 * (baseIdem hz hc1 α).1 = (baseIdem hz hc1 α).1 :=
  let h := Classical.choose_spec (exists_left_unit_inJ hz hc1 (Classical.choose_spec α.2).1)
  ⟨h.1, h.2.1⟩

/-- Maximal subgroup `H_α = e₀ J_α e₀ \ {z}`. -/
@[ext]
structure SCCGrp {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z) where
  elt : Qnz z
  inJ : InJ α elt
  left_e : (baseIdem hz hc1 α).1 * elt.1 = elt.1
  right_e : elt.1 * (baseIdem hz hc1 α).1 = elt.1

noncomputable instance {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) : Fintype (SCCGrp hz hc1 α) := by
  classical
  exact Fintype.ofEquiv
    { x : Qnz z // InJ α x ∧
        (baseIdem hz hc1 α).1 * x.1 = x.1 ∧
        x.1 * (baseIdem hz hc1 α).1 = x.1 }
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun x => ⟨x.elt, x.inJ, x.left_e, x.right_e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem sccGrp_omegaPow_eq_base {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} (x : SCCGrp hz hc1 α) :
    omegaPow x.elt.1 = (baseIdem hz hc1 α).1 := by
  let e0 := baseIdem hz hc1 α
  have hxe : x.elt.1 * e0.1 ≠ z := by
    rw [x.right_e]
    exact x.elt.2
  have hex : e0.1 * x.elt.1 ≠ z := by
    rw [x.left_e]
    exact x.elt.2
  let w : DWalk z x.elt.1 e0.1 := .cons x.elt.2 hxe (.single e0.1 e0.2)
  have hw_prod : w.prod = x.elt.1 := x.right_e
  obtain ⟨_, _, _, hew⟩ := hc1 w hex
  rw [hw_prod] at hew
  have hpowL : ∀ n : ℕ, e0.1 * powS x.elt.1 n = powS x.elt.1 n := by
    intro n
    induction n with
    | zero => exact x.left_e
    | succ n ih => simp only [powS, ← mul_assoc, ih]
  calc omegaPow x.elt.1 = e0.1 * omegaPow x.elt.1 := (hpowL _).symm
    _ = e0.1 := hew

theorem sccGrp_mul_ne_zero {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} (x y : SCCGrp hz hc1 α) : x.elt.1 * y.elt.1 ≠ z := by
  have homega := sccGrp_omegaPow_eq_base hz hc1 x
  change powS x.elt.1 (Classical.choose (exists_idempotent_pow x.elt.1)) =
    (baseIdem hz hc1 α).1 at homega
  generalize Classical.choose (exists_idempotent_pow x.elt.1) = n at homega
  cases n with
  | zero =>
    rw [powS] at homega
    rw [homega, y.left_e]
    exact y.elt.2
  | succ k =>
    intro h0
    have h1 : powS x.elt.1 k * (x.elt.1 * y.elt.1) = y.elt.1 := by
      rw [← mul_assoc,
        show powS x.elt.1 k * x.elt.1 = powS x.elt.1 (k + 1) from rfl,
        homega, y.left_e]
    rw [h0, (hz _).2] at h1
    exact y.elt.2 h1.symm

@[instance_reducible]
noncomputable def sccGrpGroup {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) : Group (SCCGrp hz hc1 α) where
  mul x y :=
    let hne := sccGrp_mul_ne_zero hz hc1 x y
    ⟨⟨x.elt.1 * y.elt.1, hne⟩, inJ_mul_closed hz hc1 x.inJ y.inJ hne,
      by rw [← mul_assoc, x.left_e], by rw [mul_assoc, y.right_e]⟩
  mul_assoc x y w := by
    apply SCCGrp.ext
    apply Subtype.ext
    exact mul_assoc x.elt.1 y.elt.1 w.elt.1
  one := ⟨baseIdem hz hc1 α, (baseIdem_spec hz hc1 α).1,
    (baseIdem_spec hz hc1 α).2, (baseIdem_spec hz hc1 α).2⟩
  one_mul x := by
    apply SCCGrp.ext
    apply Subtype.ext
    exact x.left_e
  mul_one x := by
    apply SCCGrp.ext
    apply Subtype.ext
    exact x.right_e
  inv x :=
    let n := Classical.choose (exists_idempotent_pow x.elt.1)
    if hn : n = 0 then
      ⟨baseIdem hz hc1 α, (baseIdem_spec hz hc1 α).1,
        (baseIdem_spec hz hc1 α).2, (baseIdem_spec hz hc1 α).2⟩
    else
      let k := n - 1
      have hk : n = k + 1 := by
        have hpos : 0 < n := Nat.pos_of_ne_zero hn
        have hpred := Nat.succ_pred_eq_of_pos hpos
        simpa using hpred.symm
      have hne : powS x.elt.1 k ≠ z := by
        intro h0
        have homega := sccGrp_omegaPow_eq_base hz hc1 x
        change powS x.elt.1 n = (baseIdem hz hc1 α).1 at homega
        rw [hk, powS, h0, (hz x.elt.1).1] at homega
        exact (baseIdem hz hc1 α).2 homega.symm
      have hL : ∀ m : ℕ, (baseIdem hz hc1 α).1 * powS x.elt.1 m = powS x.elt.1 m := by
        intro m
        induction m with
        | zero => exact x.left_e
        | succ m ih => simp only [powS, ← mul_assoc, ih]
      have hR : ∀ m : ℕ, powS x.elt.1 m * (baseIdem hz hc1 α).1 = powS x.elt.1 m := by
        intro m
        induction m with
        | zero => exact x.right_e
        | succ m _ => simp only [powS, mul_assoc, x.right_e]
      ⟨⟨powS x.elt.1 k, hne⟩, inJ_powS hz hc1 x.inJ k hne, hL k, hR k⟩
  inv_mul_cancel x := by
    apply SCCGrp.ext
    apply Subtype.ext
    have homega := sccGrp_omegaPow_eq_base hz hc1 x
    change powS x.elt.1 (Classical.choose (exists_idempotent_pow x.elt.1)) =
      (baseIdem hz hc1 α).1 at homega
    dsimp only
    by_cases hn : Classical.choose (exists_idempotent_pow x.elt.1) = 0
    · simp only [hn, ↓reduceIte]
      change (baseIdem hz hc1 α).1 * x.elt.1 = (baseIdem hz hc1 α).1
      rw [x.left_e]
      simpa [powS, hn] using homega
    · have hpos : 0 < Classical.choose (exists_idempotent_pow x.elt.1) :=
        Nat.pos_of_ne_zero hn
      have hk : Classical.choose (exists_idempotent_pow x.elt.1) =
          (Classical.choose (exists_idempotent_pow x.elt.1) - 1) + 1 := by
        simpa using (Nat.succ_pred_eq_of_pos hpos).symm
      simp only [hn, ↓reduceIte]
      change powS x.elt.1 (Classical.choose (exists_idempotent_pow x.elt.1) - 1) *
        x.elt.1 = (baseIdem hz hc1 α).1
      rw [hk, powS] at homega
      exact homega

/-- Left column `L₀ = { a ∈ J_α : a e₀ = a }` and right row
`R₀ = { b ∈ J_α : e₀ b = b }`. -/
abbrev L0 {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z) :=
  { a : Qnz z // InJ α a ∧ a.1 * (baseIdem hz hc1 α).1 = a.1 }

abbrev R0 {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z) :=
  { b : Qnz z // InJ α b ∧ (baseIdem hz hc1 α).1 * b.1 = b.1 }

theorem L0_has_left_inv {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} (a : L0 hz hc1 α) :
    ∃ u : R0 hz hc1 α, u.1.1 * a.1.1 = (baseIdem hz hc1 α).1 := by
  letI : Group (SCCGrp hz hc1 α) := sccGrpGroup hz hc1 α
  let e0 := baseIdem hz hc1 α
  obtain ⟨u0, v0, hu0J, _, huv⟩ := inJ_zero_simple hz hc1 a.2.1 (baseIdem_spec hz hc1 α).1
  have h1 : (e0.1 * u0.1) * a.1.1 * (v0.1 * e0.1) = e0.1 := by
    calc (e0.1 * u0.1) * a.1.1 * (v0.1 * e0.1)
        = e0.1 * (u0.1 * a.1.1 * v0.1) * e0.1 := by simp only [mul_assoc]
      _ = e0.1 * e0.1 * e0.1 := by rw [huv]
      _ = e0.1 := by rw [(baseIdem_spec hz hc1 α).2, (baseIdem_spec hz hc1 α).2]
  have heu_ne : e0.1 * u0.1 ≠ z := by
    intro h0
    rw [h0, (hz _).1, (hz _).1] at h1
    exact e0.2 h1.symm
  have hg_ne : (e0.1 * u0.1) * a.1.1 ≠ z := by
    intro h0
    rw [h0, (hz _).1] at h1
    exact e0.2 h1.symm
  have heu_inJ : InJ α ⟨e0.1 * u0.1, heu_ne⟩ :=
    inJ_mul_closed hz hc1 (baseIdem_spec hz hc1 α).1 hu0J heu_ne
  let g : SCCGrp hz hc1 α :=
    ⟨⟨(e0.1 * u0.1) * a.1.1, hg_ne⟩,
      inJ_mul_closed hz hc1 heu_inJ a.2.1 hg_ne,
      by rw [← mul_assoc, ← mul_assoc, (baseIdem_spec hz hc1 α).2],
      by rw [mul_assoc, a.2.2]⟩
  let ginv := g⁻¹
  have hprod : (ginv.elt.1 * (e0.1 * u0.1)) * a.1.1 = e0.1 := by
    calc (ginv.elt.1 * (e0.1 * u0.1)) * a.1.1
        = ginv.elt.1 * g.elt.1 := mul_assoc _ _ _
      _ = (ginv * g).elt.1 := rfl
      _ = (1 : SCCGrp hz hc1 α).elt.1 := by rw [inv_mul_cancel]
      _ = e0.1 := rfl
  have hu_ne : ginv.elt.1 * (e0.1 * u0.1) ≠ z := by
    intro h0
    rw [h0, (hz _).1] at hprod
    exact e0.2 hprod.symm
  refine ⟨⟨⟨ginv.elt.1 * (e0.1 * u0.1), hu_ne⟩,
    inJ_mul_closed hz hc1 ginv.inJ heu_inJ hu_ne,
    by rw [← mul_assoc, ginv.left_e]⟩, hprod⟩

theorem R0_has_right_inv {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} (b : R0 hz hc1 α) :
    ∃ v : L0 hz hc1 α, b.1.1 * v.1.1 = (baseIdem hz hc1 α).1 := by
  letI : Group (SCCGrp hz hc1 α) := sccGrpGroup hz hc1 α
  let e0 := baseIdem hz hc1 α
  obtain ⟨u0, v0, _, hv0J, huv⟩ := inJ_zero_simple hz hc1 b.2.1 (baseIdem_spec hz hc1 α).1
  have h1 : (e0.1 * u0.1) * (b.1.1 * (v0.1 * e0.1)) = e0.1 := by
    calc (e0.1 * u0.1) * (b.1.1 * (v0.1 * e0.1))
        = e0.1 * (u0.1 * b.1.1 * v0.1) * e0.1 := by simp only [mul_assoc]
      _ = e0.1 * e0.1 * e0.1 := by rw [huv]
      _ = e0.1 := by rw [(baseIdem_spec hz hc1 α).2, (baseIdem_spec hz hc1 α).2]
  have hve_ne : v0.1 * e0.1 ≠ z := by
    intro h0
    rw [h0, (hz _).2, (hz _).2] at h1
    exact e0.2 h1.symm
  have hg_ne : b.1.1 * (v0.1 * e0.1) ≠ z := by
    intro h0
    rw [h0, (hz _).2] at h1
    exact e0.2 h1.symm
  have hve_inJ : InJ α ⟨v0.1 * e0.1, hve_ne⟩ :=
    inJ_mul_closed hz hc1 hv0J (baseIdem_spec hz hc1 α).1 hve_ne
  let g : SCCGrp hz hc1 α :=
    ⟨⟨b.1.1 * (v0.1 * e0.1), hg_ne⟩,
      inJ_mul_closed hz hc1 b.2.1 hve_inJ hg_ne,
      by rw [← mul_assoc, b.2.2],
      by rw [mul_assoc, mul_assoc, (baseIdem_spec hz hc1 α).2]⟩
  let ginv := g⁻¹
  have hprod : b.1.1 * ((v0.1 * e0.1) * ginv.elt.1) = e0.1 := by
    calc b.1.1 * ((v0.1 * e0.1) * ginv.elt.1)
        = g.elt.1 * ginv.elt.1 := (mul_assoc _ _ _).symm
      _ = (g * ginv).elt.1 := rfl
      _ = (1 : SCCGrp hz hc1 α).elt.1 := by rw [mul_inv_cancel]
      _ = e0.1 := rfl
  have hv_ne : (v0.1 * e0.1) * ginv.elt.1 ≠ z := by
    intro h0
    rw [h0, (hz _).2] at hprod
    exact e0.2 hprod.symm
  refine ⟨⟨⟨(v0.1 * e0.1) * ginv.elt.1, hv_ne⟩,
    inJ_mul_closed hz hc1 hve_inJ ginv.inJ hv_ne,
    by rw [mul_assoc, ginv.right_e]⟩, hprod⟩

def SameRow {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z)
    (a b : L0 hz hc1 α) : Prop :=
  ∃ h : SCCGrp hz hc1 α, a.1.1 * h.elt.1 = b.1.1

def SameCol {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z)
    (a b : R0 hz hc1 α) : Prop :=
  ∃ h : SCCGrp hz hc1 α, h.elt.1 * a.1.1 = b.1.1

def rowSetoid {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z) :
    Setoid (L0 hz hc1 α) where
  r := SameRow hz hc1 α
  iseqv := by
    letI : Group (SCCGrp hz hc1 α) := sccGrpGroup hz hc1 α
    refine ⟨fun a => ⟨1, a.2.2⟩, fun {a b} ⟨h, hab⟩ => ⟨h⁻¹, ?_⟩,
      fun {a b c} ⟨h1, h1e⟩ ⟨h2, h2e⟩ => ⟨h1 * h2, ?_⟩⟩
    · calc b.1.1 * h⁻¹.elt.1
          = (a.1.1 * h.elt.1) * h⁻¹.elt.1 := by rw [hab]
        _ = a.1.1 * (h * h⁻¹).elt.1 := mul_assoc _ _ _
        _ = a.1.1 * (baseIdem hz hc1 α).1 := by rw [mul_inv_cancel]; rfl
        _ = a.1.1 := a.2.2
    · calc a.1.1 * (h1 * h2).elt.1
          = (a.1.1 * h1.elt.1) * h2.elt.1 := (mul_assoc _ _ _).symm
        _ = c.1.1 := by rw [h1e, h2e]

def colSetoid {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z) :
    Setoid (R0 hz hc1 α) where
  r := SameCol hz hc1 α
  iseqv := by
    letI : Group (SCCGrp hz hc1 α) := sccGrpGroup hz hc1 α
    refine ⟨fun a => ⟨1, a.2.2⟩, fun {a b} ⟨h, hab⟩ => ⟨h⁻¹, ?_⟩,
      fun {a b c} ⟨h1, h1e⟩ ⟨h2, h2e⟩ => ⟨h2 * h1, ?_⟩⟩
    · calc h⁻¹.elt.1 * b.1.1
          = h⁻¹.elt.1 * (h.elt.1 * a.1.1) := by rw [hab]
        _ = (h⁻¹ * h).elt.1 * a.1.1 := (mul_assoc _ _ _).symm
        _ = (baseIdem hz hc1 α).1 * a.1.1 := by rw [inv_mul_cancel]; rfl
        _ = a.1.1 := a.2.2
    · calc (h2 * h1).elt.1 * a.1.1
          = h2.elt.1 * (h1.elt.1 * a.1.1) := mul_assoc _ _ _
        _ = c.1.1 := by rw [h1e, h2e]

abbrev IIdx {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z) :=
  Quotient (rowSetoid hz hc1 α)

abbrev LIdx {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z) (α : DNontrivSCC z) :=
  Quotient (colSetoid hz hc1 α)

noncomputable def repI {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} (i : IIdx hz hc1 α) : L0 hz hc1 α :=
  Quotient.out i

noncomputable def repL {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    {α : DNontrivSCC z} (l : LIdx hz hc1 α) : R0 hz hc1 α :=
  Quotient.out l

noncomputable def unnormP {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) (l : LIdx hz hc1 α) (i : IIdx hz hc1 α) :
    Option (SCCGrp hz hc1 α) := by
  classical
  let ql := repL hz hc1 l
  let ri := repI hz hc1 i
  exact
    if h : ql.1.1 * ri.1.1 ≠ z then
      some ⟨⟨ql.1.1 * ri.1.1, h⟩,
        inJ_mul_closed hz hc1 ql.2.1 ri.2.1 h,
        by rw [← mul_assoc, ql.2.2],
        by rw [mul_assoc, ri.2.2]⟩
    else none

theorem unnormP_regular {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) :
    (∀ l, ∃ i p, unnormP hz hc1 α l i = some p) ∧
      (∀ i, ∃ l p, unnormP hz hc1 α l i = some p) := by
  classical
  constructor
  · intro l
    obtain ⟨v, hv⟩ := R0_has_right_inv hz hc1 (repL hz hc1 l)
    let i : IIdx hz hc1 α := Quotient.mk (rowSetoid hz hc1 α) v
    have hsame : SameRow hz hc1 α (repI hz hc1 i) v :=
      Quotient.exact (Quotient.out_eq i)
    obtain ⟨h, hh⟩ := hsame
    have hne : (repL hz hc1 l).1.1 * (repI hz hc1 i).1.1 ≠ z := by
      intro h0
      have h1 : (repL hz hc1 l).1.1 * v.1.1 = z := by
        rw [← hh, ← mul_assoc, h0, (hz _).1]
      rw [hv] at h1
      exact (baseIdem hz hc1 α).2 h1
    obtain ⟨p, hp⟩ : ∃ p, unnormP hz hc1 α l i = some p := by
      unfold unnormP
      simp [hne]
    exact ⟨i, p, hp⟩
  · intro i
    obtain ⟨u, hu⟩ := L0_has_left_inv hz hc1 (repI hz hc1 i)
    let l : LIdx hz hc1 α := Quotient.mk (colSetoid hz hc1 α) u
    have hsame : SameCol hz hc1 α (repL hz hc1 l) u :=
      Quotient.exact (Quotient.out_eq l)
    obtain ⟨h, hh⟩ := hsame
    have hne : (repL hz hc1 l).1.1 * (repI hz hc1 i).1.1 ≠ z := by
      intro h0
      have h1 : u.1.1 * (repI hz hc1 i).1.1 = z := by
        rw [← hh, mul_assoc, h0, (hz _).2]
      rw [hu] at h1
      exact (baseIdem hz hc1 α).2 h1
    obtain ⟨p, hp⟩ : ∃ p, unnormP hz hc1 α l i = some p := by
      unfold unnormP
      simp [hne]
    exact ⟨l, p, hp⟩

noncomputable def unnormPhi {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) (i : IIdx hz hc1 α) (h : SCCGrp hz hc1 α)
    (l : LIdx hz hc1 α) : Q :=
  (repI hz hc1 i).1.1 * h.elt.1 * (repL hz hc1 l).1.1

theorem unnormPhi_ne_zero {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) (i : IIdx hz hc1 α) (h : SCCGrp hz hc1 α)
    (l : LIdx hz hc1 α) : unnormPhi hz hc1 α i h l ≠ z := by
  obtain ⟨u, hu⟩ := L0_has_left_inv hz hc1 (repI hz hc1 i)
  obtain ⟨v, hv⟩ := R0_has_right_inv hz hc1 (repL hz hc1 l)
  intro h0
  have h1 : u.1.1 * unnormPhi hz hc1 α i h l * v.1.1 = h.elt.1 := by
    unfold unnormPhi
    calc u.1.1 * ((repI hz hc1 i).1.1 * h.elt.1 * (repL hz hc1 l).1.1) * v.1.1
        = (u.1.1 * (repI hz hc1 i).1.1) * h.elt.1 *
          ((repL hz hc1 l).1.1 * v.1.1) := by simp only [mul_assoc]
      _ = (baseIdem hz hc1 α).1 * h.elt.1 * (baseIdem hz hc1 α).1 := by rw [hu, hv]
      _ = h.elt.1 := by rw [h.left_e, h.right_e]
  rw [h0, (hz _).2, (hz _).1] at h1
  exact h.elt.2 h1.symm

theorem unnormPhi_inJ {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) (i : IIdx hz hc1 α) (h : SCCGrp hz hc1 α)
    (l : LIdx hz hc1 α) :
    InJ α ⟨unnormPhi hz hc1 α i h l, unnormPhi_ne_zero hz hc1 α i h l⟩ := by
  have h1 : (repI hz hc1 i).1.1 * h.elt.1 ≠ z := by
    intro h0
    exact unnormPhi_ne_zero hz hc1 α i h l (by unfold unnormPhi; rw [h0, (hz _).1])
  exact inJ_mul_closed hz hc1
    (inJ_mul_closed hz hc1 (repI hz hc1 i).2.1 h.inJ h1)
    (repL hz hc1 l).2.1 (unnormPhi_ne_zero hz hc1 α i h l)

theorem unnormPhi_mul {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) (i j : IIdx hz hc1 α) (h k : SCCGrp hz hc1 α)
    (l m : LIdx hz hc1 α) :
    letI := sccGrpGroup hz hc1 α
    unnormPhi hz hc1 α i h l * unnormPhi hz hc1 α j k m =
      match unnormP hz hc1 α l j with
      | none => z
      | some p => unnormPhi hz hc1 α i (h * p * k) m := by
  classical
  letI := sccGrpGroup hz hc1 α
  have hmul_elt : ∀ a b : SCCGrp hz hc1 α, (a * b).elt.1 = a.elt.1 * b.elt.1 := by
    intro a b
    rfl
  unfold unnormPhi unnormP
  by_cases hp : (repL hz hc1 l).1.1 * (repI hz hc1 j).1.1 ≠ z
  · simp [hp, hmul_elt, mul_assoc]
  · push_neg at hp
    simp [hp]
    calc (repI hz hc1 i).1.1 * h.elt.1 * (repL hz hc1 l).1.1 *
          ((repI hz hc1 j).1.1 * k.elt.1 * (repL hz hc1 m).1.1)
        = ((repI hz hc1 i).1.1 * h.elt.1) *
            (((repL hz hc1 l).1.1 * (repI hz hc1 j).1.1) *
              (k.elt.1 * (repL hz hc1 m).1.1)) := by simp only [mul_assoc]
      _ = z := by rw [hp, (hz _).1, (hz _).2]

theorem unnormPhi_inj {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) {i j : IIdx hz hc1 α} {h k : SCCGrp hz hc1 α}
    {l m : LIdx hz hc1 α}
    (heq : unnormPhi hz hc1 α i h l = unnormPhi hz hc1 α j k m) :
    i = j ∧ h = k ∧ l = m := by
  letI := sccGrpGroup hz hc1 α
  obtain ⟨u, hu⟩ := L0_has_left_inv hz hc1 (repI hz hc1 i)
  obtain ⟨v, hv⟩ := R0_has_right_inv hz hc1 (repL hz hc1 l)
  have h1 : (repI hz hc1 i).1.1 * h.elt.1 =
      (repI hz hc1 j).1.1 * (k.elt.1 * ((repL hz hc1 m).1.1 * v.1.1)) := by
    have hmul := congrArg (· * v.1.1) heq
    unfold unnormPhi at hmul
    simpa [mul_assoc, hv, h.right_e] using hmul
  have hmv_ne : (repL hz hc1 m).1.1 * v.1.1 ≠ z := by
    intro h0
    rw [h0, (hz _).2, (hz _).2] at h1
    have h2 := congrArg (u.1.1 * ·) h1
    rw [← mul_assoc, hu, h.left_e, (hz _).2] at h2
    exact h.elt.2 h2
  let mv : SCCGrp hz hc1 α :=
    ⟨⟨(repL hz hc1 m).1.1 * v.1.1, hmv_ne⟩,
      inJ_mul_closed hz hc1 (repL hz hc1 m).2.1 v.2.1 hmv_ne,
      by rw [← mul_assoc, (repL hz hc1 m).2.2],
      by rw [mul_assoc, v.2.2]⟩
  have hij : i = j := by
    have hsame : SameRow hz hc1 α (repI hz hc1 j) (repI hz hc1 i) :=
      ⟨k * mv * h⁻¹, by
        calc (repI hz hc1 j).1.1 * (k * mv * h⁻¹).elt.1
            = ((repI hz hc1 j).1.1 * (k.elt.1 * mv.elt.1)) * h⁻¹.elt.1 := by
              simp only [mul_assoc]; rfl
          _ = ((repI hz hc1 i).1.1 * h.elt.1) * h⁻¹.elt.1 := by rw [← h1]
          _ = (repI hz hc1 i).1.1 * (h * h⁻¹).elt.1 := mul_assoc _ _ _
          _ = (repI hz hc1 i).1.1 := by
              rw [mul_inv_cancel]
              exact (repI hz hc1 i).2.2⟩
    have hq : Quotient.mk (rowSetoid hz hc1 α) (repI hz hc1 j) =
        Quotient.mk (rowSetoid hz hc1 α) (repI hz hc1 i) :=
      Quotient.sound hsame
    simpa [repI] using hq.symm
  subst hij
  have h2 : h.elt.1 * (repL hz hc1 l).1.1 = k.elt.1 * (repL hz hc1 m).1.1 := by
    have hmul := congrArg (u.1.1 * ·) heq
    unfold unnormPhi at hmul
    simp only [← mul_assoc, hu, h.left_e, k.left_e] at hmul
    exact hmul
  have hlm : l = m := by
    have hsame : SameCol hz hc1 α (repL hz hc1 l) (repL hz hc1 m) :=
      ⟨k⁻¹ * h, by
        calc (k⁻¹ * h).elt.1 * (repL hz hc1 l).1.1
            = k⁻¹.elt.1 * (h.elt.1 * (repL hz hc1 l).1.1) := mul_assoc _ _ _
          _ = k⁻¹.elt.1 * (k.elt.1 * (repL hz hc1 m).1.1) := by rw [h2]
          _ = (k⁻¹ * k).elt.1 * (repL hz hc1 m).1.1 := (mul_assoc _ _ _).symm
          _ = (repL hz hc1 m).1.1 := by
              rw [inv_mul_cancel]
              exact (repL hz hc1 m).2.2⟩
    have hq : Quotient.mk (colSetoid hz hc1 α) (repL hz hc1 l) =
        Quotient.mk (colSetoid hz hc1 α) (repL hz hc1 m) :=
      Quotient.sound hsame
    simpa [repL] using hq
  subst hlm
  have hhk : h = k := by
    apply SCCGrp.ext
    apply Subtype.ext
    have hmul := congrArg (· * v.1.1) h2
    rw [mul_assoc, mul_assoc, hv, h.right_e, k.right_e] at hmul
    exact hmul
  exact ⟨rfl, hhk, rfl⟩

theorem unnormPhi_surj {z : Q} (hz : IsZero z) (hc1 : C1ClosedRegular z)
    (α : DNontrivSCC z) {x : Qnz z} (hx : InJ α x) :
    ∃ i h l, unnormPhi hz hc1 α i h l = x.1 := by
  letI := sccGrpGroup hz hc1 α
  let e0 := baseIdem hz hc1 α
  have he0 := baseIdem_spec hz hc1 α
  obtain ⟨a, b, haJ, hbJ, haxb⟩ := inJ_zero_simple hz hc1 hx he0.1
  have hbig : a.1 * (x.1 * (b.1 * e0.1 * a.1)) * x.1 * b.1 = e0.1 := by
    calc a.1 * (x.1 * (b.1 * e0.1 * a.1)) * x.1 * b.1
        = (a.1 * x.1 * b.1) * e0.1 * (a.1 * x.1 * b.1) := by simp only [mul_assoc]
      _ = e0.1 * e0.1 * e0.1 := by rw [haxb]
      _ = e0.1 := by rw [he0.2, he0.2]
  have hy_ne : b.1 * e0.1 * a.1 ≠ z := by
    intro h0
    rw [h0, (hz _).2, (hz _).2, (hz _).1, (hz _).1] at hbig
    exact e0.2 hbig.symm
  have hxy_ne : x.1 * (b.1 * e0.1 * a.1) ≠ z := by
    intro h0
    rw [h0, (hz _).2, (hz _).1, (hz _).1] at hbig
    exact e0.2 hbig.symm
  have hyx_ne : (b.1 * e0.1 * a.1) * x.1 ≠ z := by
    intro h0
    have h1 : a.1 * x.1 * ((b.1 * e0.1 * a.1) * x.1) * b.1 = e0.1 := by
      simpa [mul_assoc] using hbig
    rw [h0, (hz _).2, (hz _).1] at h1
    exact e0.2 h1.symm
  let e := x.1 * (b.1 * e0.1 * a.1)
  have he_idem : e * e = e := by
    calc e * e = x.1 * b.1 * e0.1 * (a.1 * x.1 * b.1) * e0.1 * a.1 := by
          simp only [e, mul_assoc]
      _ = x.1 * b.1 * (e0.1 * e0.1 * e0.1) * a.1 := by
            rw [haxb]; simp only [e0, mul_assoc]
      _ = e := by rw [he0.2, he0.2]; simp only [e, e0, mul_assoc]
  let w : DWalk z x.1 (b.1 * e0.1 * a.1) := .cons x.2 hxy_ne (.single _ hy_ne)
  obtain ⟨_, _, hex, _⟩ := hc1 w hyx_ne
  change omegaPow e * x.1 = x.1 at hex
  rw [omegaPow_of_idem he_idem] at hex
  have hbe_ne : b.1 * e0.1 ≠ z := by
    intro h0
    exact hy_ne (by rw [h0, (hz _).1])
  have hl_ne : x.1 * (b.1 * e0.1) ≠ z := by
    intro h0
    have : e = z := by simp only [e, ← mul_assoc, h0, (hz _).1]
    exact hxy_ne this
  have hea_ne : e0.1 * a.1 ≠ z := by
    intro h0
    exact hy_ne (by rw [mul_assoc, h0, (hz _).2])
  have hr_ne : (e0.1 * a.1) * x.1 ≠ z := by
    intro h0
    have : e * x.1 = z := by
      calc e * x.1 = x.1 * b.1 * ((e0.1 * a.1) * x.1) := by simp only [e, mul_assoc]
        _ = z := by rw [h0, (hz _).2]
    rw [hex] at this
    exact x.2 this
  let lElt : L0 hz hc1 α :=
    ⟨⟨x.1 * (b.1 * e0.1), hl_ne⟩,
      inJ_mul_closed hz hc1 hx
        (inJ_mul_closed hz hc1 hbJ he0.1 hbe_ne) hl_ne,
      by rw [mul_assoc, mul_assoc, he0.2]⟩
  let rElt : R0 hz hc1 α :=
    ⟨⟨(e0.1 * a.1) * x.1, hr_ne⟩,
      inJ_mul_closed hz hc1
        (inJ_mul_closed hz hc1 he0.1 haJ hea_ne) hx hr_ne,
      by rw [← mul_assoc, ← mul_assoc, he0.2]⟩
  let i : IIdx hz hc1 α := Quotient.mk (rowSetoid hz hc1 α) lElt
  let l : LIdx hz hc1 α := Quotient.mk (colSetoid hz hc1 α) rElt
  obtain ⟨h1, hh1⟩ := Quotient.exact (Quotient.out_eq i)
  obtain ⟨h2, hh2⟩ := Quotient.exact (Quotient.out_eq l)
  have hh1' : (repI hz hc1 i).1.1 * h1.elt.1 = lElt.1.1 := by
    simpa [repI] using hh1
  have hh2' : h2.elt.1 * (repL hz hc1 l).1.1 = rElt.1.1 := by
    simpa [repL] using hh2
  refine ⟨i, h1 * h2, l, ?_⟩
  unfold unnormPhi
  calc (repI hz hc1 i).1.1 * (h1 * h2).elt.1 * (repL hz hc1 l).1.1
      = ((repI hz hc1 i).1.1 * h1.elt.1) *
          (h2.elt.1 * (repL hz hc1 l).1.1) := by
            rw [show (h1 * h2).elt.1 = h1.elt.1 * h2.elt.1 from rfl]
            simp only [mul_assoc]
    _ = lElt.1.1 * rElt.1.1 := by rw [hh1', hh2']
    _ = e * x.1 := by
          simp only [lElt, rElt, e, e0, mul_assoc]
          rw [← mul_assoc (baseIdem hz hc1 α).1 (baseIdem hz hc1 α).1 (a.1 * x.1), he0.2]
    _ = x.1 := hex

end ReesUnnormalized

/-! ## Section 3. Lemma 3.2 Part 2: Holonomy Triviality via (C2) and 0-1 Normalization -/

section HolonomyNormalization

variable {I Λ H : Type} [Group H]

inductive GHWalk (P : Λ → I → Option H) : (I ⊕ Λ) → (I ⊕ Λ) → Type
  | nil (v : I ⊕ Λ) : GHWalk P v v
  | toLeft {l : Λ} {i : I} {p : H} {v : I ⊕ Λ} (h : P l i = some p)
      (rest : GHWalk P (Sum.inl i) v) : GHWalk P (Sum.inr l) v
  | toRight {i : I} {l : Λ} {p : H} {v : I ⊕ Λ} (h : P l i = some p)
      (rest : GHWalk P (Sum.inr l) v) : GHWalk P (Sum.inl i) v

def GHWalk.weight {P : Λ → I → Option H} {u v : I ⊕ Λ} : GHWalk P u v → H
  | .nil _ => 1
  | .toLeft (p := p) _ rest => p * rest.weight
  | .toRight (p := p) _ rest => p⁻¹ * rest.weight

def GHWalk.append {P : Λ → I → Option H} {u v w : I ⊕ Λ} :
    GHWalk P u v → GHWalk P v w → GHWalk P u w
  | .nil _, w2 => w2
  | .toLeft h rest, w2 => .toLeft h (rest.append w2)
  | .toRight h rest, w2 => .toRight h (rest.append w2)

theorem GHWalk.weight_append {P : Λ → I → Option H} {u v w : I ⊕ Λ}
    (w1 : GHWalk P u v) (w2 : GHWalk P v w) :
    (w1.append w2).weight = w1.weight * w2.weight := by
  induction w1 with
  | nil _ => exact (one_mul _).symm
  | toLeft _ rest ih => simp only [GHWalk.append, GHWalk.weight, ih, mul_assoc]
  | toRight _ rest ih => simp only [GHWalk.append, GHWalk.weight, ih, mul_assoc]

def GHWalk.rev {P : Λ → I → Option H} {u v : I ⊕ Λ} : GHWalk P u v → GHWalk P v u
  | .nil v => .nil v
  | .toLeft h rest => rest.rev.append (.toRight h (.nil _))
  | .toRight h rest => rest.rev.append (.toLeft h (.nil _))

theorem GHWalk.weight_rev {P : Λ → I → Option H} {u v : I ⊕ Λ}
    (w : GHWalk P u v) : w.rev.weight = w.weight⁻¹ := by
  induction w with
  | nil _ => simp [GHWalk.rev, GHWalk.weight]
  | toLeft h rest ih =>
    rename_i l i p v
    simp [GHWalk.rev, GHWalk.weight_append, GHWalk.weight, ih, mul_inv_rev]
  | toRight h rest ih =>
    rename_i i l p v
    simp [GHWalk.rev, GHWalk.weight_append, GHWalk.weight, ih, mul_inv_rev]

def GHWalk.length {P : Λ → I → Option H} {u v : I ⊕ Λ} : GHWalk P u v → ℕ
  | .nil _ => 0
  | .toLeft _ rest => rest.length + 1
  | .toRight _ rest => rest.length + 1

theorem GHWalk.weight_cast_start {P : Λ → I → Option H} {u u' v : I ⊕ Λ}
    (h : u = u') (w : GHWalk P u v) : (h ▸ w).weight = w.weight := by
  cases h
  rfl

def ghWalkSetoid (P : Λ → I → Option H) : Setoid (I ⊕ Λ) where
  r u v := Nonempty (GHWalk P u v)
  iseqv :=
    ⟨fun v => ⟨.nil v⟩,
     fun ⟨w⟩ => ⟨w.rev⟩,
     fun ⟨w1⟩ ⟨w2⟩ => ⟨w1.append w2⟩⟩

theorem ghWalk_odd_idemCore {Q : Type} [Semigroup Q] {P : Λ → I → Option H}
    (Phi : I → H → Λ → Q)
    (hmul : ∀ i j h k l m p, P l j = some p →
      Phi i h l * Phi j k m = Phi i (h * p * k) m)
    {u v : I ⊕ Λ} (w : GHWalk P u v) :
    ∀ {i : I} {l : Λ}, u = Sum.inl i → v = Sum.inr l → IdemCore (Phi i w.weight l) := by
  have aux : ∀ n, ∀ {u v : I ⊕ Λ} (w : GHWalk P u v), w.length = n →
      ∀ {i : I} {l : Λ}, u = Sum.inl i → v = Sum.inr l →
        IdemCore (Phi i w.weight l) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v w hlen i l hu hv
      cases w with
      | nil v0 =>
        exact absurd (hu.symm.trans hv) (by simp)
      | toLeft _ _ =>
        exact absurd hu (by simp)
      | toRight h1 rest =>
        rename_i i0 l0 p0
        injection hu with hi
        subst hi
        cases rest with
        | nil _ =>
          injection hv with hl
          subst hl
          have hidem : Phi i0 p0⁻¹ l0 * Phi i0 p0⁻¹ l0 = Phi i0 p0⁻¹ l0 := by
            rw [hmul i0 i0 p0⁻¹ p0⁻¹ l0 l0 p0 h1, inv_mul_cancel, one_mul]
          simpa [GHWalk.weight] using IdemCore.of_idem hidem
        | toLeft h2 rest2 =>
          rename_i j q1
          have hlt : rest2.length < n := by
            simp [GHWalk.length] at hlen
            omega
          have hrest2 : IdemCore (Phi j rest2.weight l) :=
            ih rest2.length hlt rest2 rfl rfl hv
          have hidem : Phi i0 p0⁻¹ l0 * Phi i0 p0⁻¹ l0 = Phi i0 p0⁻¹ l0 := by
            rw [hmul i0 i0 p0⁻¹ p0⁻¹ l0 l0 p0 h1, inv_mul_cancel, one_mul]
          have hprod := IdemCore.mul (IdemCore.of_idem hidem) hrest2
          rw [hmul i0 j p0⁻¹ rest2.weight l0 l q1 h2] at hprod
          simpa [GHWalk.weight, mul_assoc] using hprod
  intro i l hu hv
  exact aux w.length w rfl hu hv

theorem ghWalk_closed_weight_one {Q : Type} [Semigroup Q] (hc2 : C2Aperiodic (Q := Q))
    {P : Λ → I → Option H}
    (hreg : (∀ l, ∃ i p, P l i = some p) ∧ (∀ i, ∃ l p, P l i = some p))
    (Phi : I → H → Λ → Q)
    (hmul : ∀ i j h k l m p, P l j = some p →
      Phi i h l * Phi j k m = Phi i (h * p * k) m)
    (hinj : ∀ {i j h k l m}, Phi i h l = Phi j k m → i = j ∧ h = k ∧ l = m)
    {v : I ⊕ Λ} (w : GHWalk P v v) : w.weight = 1 := by
  have hleft : ∀ {i : I} (wl : GHWalk P (Sum.inl i) (Sum.inl i)), wl.weight = 1 := by
    intro i wl
    obtain ⟨l, p, hp⟩ := hreg.2 i
    let w' : GHWalk P (Sum.inl i) (Sum.inr l) := wl.append (.toRight hp (.nil _))
    have hcore : IdemCore (Phi i w'.weight l) := ghWalk_odd_idemCore Phi hmul w' rfl rfl
    have hw' : w'.weight = wl.weight * p⁻¹ := by
      rw [GHWalk.weight_append]
      simp [GHWalk.weight]
    rw [hw'] at hcore
    have haper := hc2 _ hcore
    rw [hmul i i (wl.weight * p⁻¹) (wl.weight * p⁻¹) l l p hp,
      hmul i i ((wl.weight * p⁻¹) * p * (wl.weight * p⁻¹))
        (wl.weight * p⁻¹) l l p hp] at haper
    have heq := (hinj haper).2.1
    have hsimp : wl.weight * wl.weight * wl.weight * p⁻¹ =
        wl.weight * wl.weight * p⁻¹ := by
      simpa [mul_assoc, inv_mul_cancel_right] using heq
    have h1 := mul_right_cancel hsimp
    have h2 : wl.weight * wl.weight * wl.weight = wl.weight * wl.weight * 1 := by
      simpa using h1
    exact mul_left_cancel h2
  cases v with
  | inl i => exact hleft w
  | inr l =>
    obtain ⟨i, p, hp⟩ := hreg.1 l
    have hw1 : ((GHWalk.toRight hp (.nil _)).append
        (w.append (GHWalk.toLeft hp (.nil _)))).weight = 1 :=
      hleft _
    rw [GHWalk.weight_append, GHWalk.weight_append] at hw1
    simp only [GHWalk.weight, mul_one] at hw1
    have h2 : p⁻¹ * w.weight * p = p⁻¹ * 1 * p := by simpa [mul_assoc] using hw1
    exact mul_left_cancel (mul_right_cancel h2)

theorem exists_01_rescaling {Q : Type} [Semigroup Q] (hc2 : C2Aperiodic (Q := Q))
    {P : Λ → I → Option H}
    (hreg : (∀ l, ∃ i p, P l i = some p) ∧ (∀ i, ∃ l p, P l i = some p))
    (Phi : I → H → Λ → Q)
    (hmul : ∀ i j h k l m p, P l j = some p →
      Phi i h l * Phi j k m = Phi i (h * p * k) m)
    (hinj : ∀ {i j h k l m}, Phi i h l = Phi j k m → i = j ∧ h = k ∧ l = m) :
    ∃ (r : Λ → H) (c : I → H), ∀ l i p, P l i = some p → r l * p * c i = 1 := by
  let S := ghWalkSetoid P
  let root : Quotient S → I ⊕ Λ := Quotient.out
  let pathTo : ∀ v : I ⊕ Λ, GHWalk P (root (Quotient.mk S v)) v :=
    fun v => Classical.choice (Quotient.exact (Quotient.out_eq (Quotient.mk S v)))
  let pot : I ⊕ Λ → H := fun v => (pathTo v).weight
  refine ⟨fun l => pot (Sum.inr l), fun i => (pot (Sum.inl i))⁻¹, ?_⟩
  intro l i p hp
  have hcomp : Quotient.mk S (Sum.inr l) = Quotient.mk S (Sum.inl i) :=
    Quotient.sound ⟨.toLeft hp (.nil _)⟩
  let pL : GHWalk P (root (Quotient.mk S (Sum.inr l))) (Sum.inr l) := pathTo (Sum.inr l)
  let hroot : root (Quotient.mk S (Sum.inr l)) =
      root (Quotient.mk S (Sum.inl i)) := congrArg root hcomp
  let pI : GHWalk P (root (Quotient.mk S (Sum.inr l))) (Sum.inl i) :=
    hroot.symm ▸ pathTo (Sum.inl i)
  have hpI_wt : pI.weight = pot (Sum.inl i) := by
    change (hroot.symm ▸ pathTo (Sum.inl i)).weight = (pathTo (Sum.inl i)).weight
    exact GHWalk.weight_cast_start hroot.symm (pathTo (Sum.inl i))
  let wclosed : GHWalk P (root (Quotient.mk S (Sum.inr l)))
      (root (Quotient.mk S (Sum.inr l))) :=
    pL.append ((GHWalk.toLeft hp (.nil _)).append pI.rev)
  have h1 := ghWalk_closed_weight_one hc2 hreg Phi hmul hinj wclosed
  rw [GHWalk.weight_append, GHWalk.weight_append, GHWalk.weight_rev, hpI_wt] at h1
  simpa [GHWalk.weight, pot, mul_assoc] using h1

end HolonomyNormalization

/-! ## Section 4. Packaged Regular 0-1 Rees Representation (Lemma 3.2) -/

structure ReesRep {Q : Type} [Semigroup Q] (z : Q) (α : DNontrivSCC z) where
  I : Type
  Λ : Type
  H : Type
  instFinI : Fintype I
  instFinL : Fintype Λ
  instFinH : Fintype H
  instDecI : DecidableEq I
  instDecL : DecidableEq Λ
  instDecH : DecidableEq H
  instGrpH : Group H
  P : Λ → I → Bool
  P_reg : IsRegularMatrix P
  toQ : Rees0 I H Λ P → Q
  toQ_none : toQ ⟨none⟩ = z
  toQ_mul : ∀ a b, toQ (a * b) = toQ a * toQ b
  toQ_ne : ∀ i h l, toQ ⟨some (i, h, l)⟩ ≠ z
  toQ_inJ : ∀ i h l, InJ α ⟨toQ ⟨some (i, h, l)⟩, toQ_ne i h l⟩
  toQ_inj : ∀ {i j h k l m},
    toQ ⟨some (i, h, l)⟩ = toQ ⟨some (j, k, m)⟩ → i = j ∧ h = k ∧ l = m
  toQ_surj : ∀ {x : Qnz z}, InJ α x → ∃ i h l, toQ ⟨some (i, h, l)⟩ = x.1

attribute [instance] ReesRep.instFinI ReesRep.instFinL ReesRep.instFinH
  ReesRep.instDecI ReesRep.instDecL ReesRep.instDecH ReesRep.instGrpH

/-- **Lemma 3.2**: Every non-trivial SCC under (C1) and (C2) has a regular 0-1 Rees representation. -/
theorem lemma_3_2 {Q : Type} [Semigroup Q] [Fintype Q] {z : Q} (hz : IsZero z)
    (hc1 : C1ClosedRegular z) (hc2 : C2Aperiodic (Q := Q)) (α : DNontrivSCC z) :
    Nonempty (ReesRep z α) := by
  classical
  letI : Group (SCCGrp hz hc1 α) := sccGrpGroup hz hc1 α
  have hmul_some : ∀ i j h k l m p, unnormP hz hc1 α l j = some p →
      unnormPhi hz hc1 α i h l * unnormPhi hz hc1 α j k m =
        unnormPhi hz hc1 α i (h * p * k) m := by
    intro i j h k l m p hp
    have := unnormPhi_mul hz hc1 α i j h k l m
    rw [hp] at this
    exact this
  obtain ⟨r, c, hrc⟩ :=
    exists_01_rescaling hc2 (unnormP_regular hz hc1 α) (unnormPhi hz hc1 α)
      hmul_some (fun h => unnormPhi_inj hz hc1 α h)
  let P01 : LIdx hz hc1 α → IIdx hz hc1 α → Bool :=
    fun l i => (unnormP hz hc1 α l i).isSome
  have hreg01 : IsRegularMatrix P01 := by
    obtain ⟨hR, hC⟩ := unnormP_regular hz hc1 α
    exact ⟨fun l => let ⟨i, p, hp⟩ := hR l; ⟨i, by simp [P01, hp]⟩,
      fun i => let ⟨l, p, hp⟩ := hC i; ⟨l, by simp [P01, hp]⟩⟩
  let toQ : Rees0 (IIdx hz hc1 α) (SCCGrp hz hc1 α) (LIdx hz hc1 α) P01 → Q :=
    fun s => match s.val with
      | none => z
      | some (i, h, l) => unnormPhi hz hc1 α i (c i * h * r l) l
  haveI : Fintype (IIdx hz hc1 α) := Quotient.fintype (rowSetoid hz hc1 α)
  haveI : Fintype (LIdx hz hc1 α) := Quotient.fintype (colSetoid hz hc1 α)
  refine ⟨⟨IIdx hz hc1 α, LIdx hz hc1 α, SCCGrp hz hc1 α,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    P01, hreg01, toQ, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b
    rcases a with ⟨_ | ⟨i, h, l⟩⟩ <;> rcases b with ⟨_ | ⟨j, k, m⟩⟩
    · exact ((hz z).1).symm
    · exact ((hz _).1).symm
    · exact ((hz _).2).symm
    · change toQ (reesMul ⟨some (i, h, l)⟩ ⟨some (j, k, m)⟩) =
        unnormPhi hz hc1 α i (c i * h * r l) l *
          unnormPhi hz hc1 α j (c j * k * r m) m
      rw [unnormPhi_mul]
      cases hp : unnormP hz hc1 α l j with
      | none => simp [toQ, reesMul, P01, hp]
      | some p =>
        simp only [toQ, reesMul, P01, hp, Option.isSome_some, ↓reduceIte]
        have h1 : r l * p * c j = 1 := hrc l j p hp
        congr 1
        calc c i * (h * k) * r m
            = c i * h * 1 * k * r m := by simp [mul_assoc]
          _ = c i * h * (r l * p * c j) * k * r m := by rw [h1]
          _ = c i * h * r l * p * (c j * k * r m) := by simp only [mul_assoc]
  · intro i h l
    exact unnormPhi_ne_zero hz hc1 α i (c i * h * r l) l
  · intro i h l
    exact unnormPhi_inJ hz hc1 α i (c i * h * r l) l
  · intro i j h k l m heq
    obtain ⟨hi, hmid, hl⟩ := unnormPhi_inj hz hc1 α heq
    subst hi
    subst hl
    have hk : h = k := mul_left_cancel (mul_right_cancel hmid)
    exact ⟨rfl, hk, rfl⟩
  · intro x hx
    obtain ⟨i, g, l, hg⟩ := unnormPhi_surj hz hc1 α hx
    refine ⟨i, (c i)⁻¹ * g * (r l)⁻¹, l, ?_⟩
    change unnormPhi hz hc1 α i (c i * ((c i)⁻¹ * g * (r l)⁻¹) * r l) l = x.1
    have hsimp : c i * ((c i)⁻¹ * g * (r l)⁻¹) * r l = g := by simp [mul_assoc]
    rw [hsimp, hg]

/-! ## Section 5. Lemma 3.4: Graham–Houghton Alternating Path Squeeze Lemma -/

section GHSqueeze

variable {I Λ : Type}

def GHEdge (P : Λ → I → Bool) : (I ⊕ Λ) → (I ⊕ Λ) → Prop
  | Sum.inr l, Sum.inl i => P l i = true
  | _, _ => False

def ghSetoid (P : Λ → I → Bool) : Setoid (I ⊕ Λ) where
  r := Relation.EqvGen (GHEdge P)
  iseqv :=
    ⟨fun _ => Relation.EqvGen.refl _,
     fun h => Relation.EqvGen.symm _ _ h,
     fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩

def GHComp (P : Λ → I → Bool) : Type := Quotient (ghSetoid P)

def ghComp (P : Λ → I → Bool) (v : I ⊕ Λ) : GHComp P :=
  Quotient.mk (ghSetoid P) v

theorem ghComp_eq_of_P {P : Λ → I → Bool} {l : Λ} {i : I} (h : P l i = true) :
    ghComp P (Sum.inr l) = ghComp P (Sum.inl i) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (by simpa [GHEdge] using h))

/-- Alternating path in `GH(P)` starting at `i : I` and ending at `l : Λ`. -/
inductive GHAltPath (P : Λ → I → Bool) : I → Λ → Type
  | edge (i : I) (l : Λ) (h : P l i = true) : GHAltPath P i l
  | step {i j : I} {l m : Λ} (h1 : P l i = true) (h2 : P l j = true)
      (rest : GHAltPath P j m) : GHAltPath P i m

def GHAltPath.append {P : Λ → I → Bool} {i j : I} {l m : Λ}
    (p1 : GHAltPath P i l) (hlj : P l j = true) (p2 : GHAltPath P j m) :
    GHAltPath P i m :=
  match p1 with
  | .edge _ _ h => .step h hlj p2
  | .step h1 h2 rest => .step h1 h2 (rest.append hlj p2)

def GHAltPath.reverseBridge {P : Λ → I → Bool} {i j : I} {l m : Λ}
    (p : GHAltPath P i l) (hmi : P m i = true) (hlj : P l j = true) :
    GHAltPath P j m :=
  match p with
  | .edge _ _ h => .step hlj h (.edge _ _ hmi)
  | .step h1 h2 rest => (rest.reverseBridge h2 hlj).append h1 (.edge _ _ hmi)

theorem ghAltPath_of_eqv {P : Λ → I → Bool} (hreg : IsRegularMatrix P) {i : I} {l : Λ}
    (h : ghComp P (Sum.inl i) = ghComp P (Sum.inr l)) : Nonempty (GHAltPath P i l) := by
  let R : (I ⊕ Λ) → (I ⊕ Λ) → Prop
    | Sum.inl a, Sum.inr b => Nonempty (GHAltPath P a b)
    | Sum.inr b, Sum.inl a => Nonempty (GHAltPath P a b)
    | Sum.inl a, Sum.inl b => ∃ m, P m a = true ∧ Nonempty (GHAltPath P b m)
    | Sum.inr a, Sum.inr b => ∃ k, P a k = true ∧ Nonempty (GHAltPath P k b)
  have hrel : ∀ u v, Relation.EqvGen (GHEdge P) u v → R u v := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      cases a with
      | inl _ => exact False.elim hab
      | inr l0 =>
        cases b with
        | inr _ => exact False.elim hab
        | inl i0 => exact ⟨.edge i0 l0 hab⟩
    | refl a =>
      cases a with
      | inl i0 =>
        obtain ⟨l0, hl0⟩ := hreg.2 i0
        exact ⟨l0, hl0, ⟨.edge i0 l0 hl0⟩⟩
      | inr l0 =>
        obtain ⟨i0, hi0⟩ := hreg.1 l0
        exact ⟨i0, hi0, ⟨.edge i0 l0 hi0⟩⟩
    | symm a b _ ih =>
      cases a with
      | inl i1 =>
        cases b with
        | inl i2 =>
          obtain ⟨m, hm, ⟨p⟩⟩ := ih
          obtain ⟨l2, hl2⟩ := hreg.2 i2
          exact ⟨l2, hl2, ⟨p.reverseBridge hl2 hm⟩⟩
        | inr l2 => exact ih
      | inr l1 =>
        cases b with
        | inl i2 => exact ih
        | inr l2 =>
          obtain ⟨k, hk, ⟨p⟩⟩ := ih
          obtain ⟨j, hj⟩ := hreg.1 l2
          exact ⟨j, hj, ⟨p.reverseBridge hk hj⟩⟩
    | trans a b c _ _ ih1 ih2 =>
      cases a with
      | inl i1 =>
        cases b with
        | inl i2 =>
          obtain ⟨m, hm, ⟨p1⟩⟩ := ih1
          cases c with
          | inl i3 =>
            obtain ⟨m2, hm2, ⟨p2⟩⟩ := ih2
            exact ⟨m, hm, ⟨p2.append hm2 p1⟩⟩
          | inr l3 =>
            obtain ⟨p2⟩ := ih2
            obtain ⟨m2, hm2⟩ := hreg.2 i2
            exact ⟨(p1.reverseBridge hm2 hm).append hm2 p2⟩
        | inr l2 =>
          obtain ⟨p1⟩ := ih1
          cases c with
          | inl i3 =>
            obtain ⟨p2⟩ := ih2
            obtain ⟨m1, hm1⟩ := hreg.2 i1
            obtain ⟨j, hj⟩ := hreg.1 l2
            exact ⟨m1, hm1, ⟨p2.append hj (p1.reverseBridge hm1 hj)⟩⟩
          | inr l3 =>
            obtain ⟨k, hk, ⟨p2⟩⟩ := ih2
            exact ⟨p1.append hk p2⟩
      | inr l1 =>
        cases b with
        | inl i2 =>
          obtain ⟨p1⟩ := ih1
          cases c with
          | inl i3 =>
            obtain ⟨m, hm, ⟨p2⟩⟩ := ih2
            exact ⟨p2.append hm p1⟩
          | inr l3 =>
            obtain ⟨p2⟩ := ih2
            obtain ⟨k, hk⟩ := hreg.1 l1
            obtain ⟨m, hm⟩ := hreg.2 i2
            exact ⟨k, hk, ⟨(p1.reverseBridge hm hk).append hm p2⟩⟩
        | inr l2 =>
          obtain ⟨k, hk, ⟨p1⟩⟩ := ih1
          cases c with
          | inl i3 =>
            obtain ⟨p2⟩ := ih2
            obtain ⟨j, hj⟩ := hreg.1 l2
            exact ⟨p2.append hj (p1.reverseBridge hk hj)⟩
          | inr l3 =>
            obtain ⟨k2, hk2, ⟨p2⟩⟩ := ih2
            exact ⟨k, hk, ⟨p1.append hk2 p2⟩⟩
  exact hrel _ _ (Quotient.exact h)

end GHSqueeze

section Lemma34

variable {Q : Type} [Semigroup Q] {z : Q} {α : DNontrivSCC z}

theorem reesRep_idem {R : ReesRep z α} {i : R.I} {l : R.Λ} (h : R.P l i = true) :
    R.toQ ⟨some (i, 1, l)⟩ * R.toQ ⟨some (i, 1, l)⟩ = R.toQ ⟨some (i, 1, l)⟩ := by
  have hmul : (⟨some (i, 1, l)⟩ : Rees0 R.I R.H R.Λ R.P) * ⟨some (i, 1, l)⟩ =
      ⟨some (i, 1, l)⟩ := by
    apply Rees0.ext
    change (reesMul ⟨some (i, (1 : R.H), l)⟩ ⟨some (i, 1, l)⟩).val = some (i, 1, l)
    simp [reesMul, h]
  rw [← R.toQ_mul, hmul]

theorem reesRep_mul_some_true {R : ReesRep z α} {i j : R.I} {h k : R.H} {l m : R.Λ}
    (hp : R.P l j = true) :
    R.toQ ⟨some (i, h, l)⟩ * R.toQ ⟨some (j, k, m)⟩ =
      R.toQ ⟨some (i, h * k, m)⟩ := by
  have hmul : (⟨some (i, h, l)⟩ : Rees0 R.I R.H R.Λ R.P) * ⟨some (j, k, m)⟩ =
      ⟨some (i, h * k, m)⟩ := by
    apply Rees0.ext
    change (reesMul ⟨some (i, h, l)⟩ ⟨some (j, k, m)⟩).val = some (i, h * k, m)
    simp [reesMul, hp]
  rw [← R.toQ_mul, hmul]

theorem reesRep_mul_some_false {R : ReesRep z α} {i j : R.I} {h k : R.H} {l m : R.Λ}
    (hp : R.P l j = false) :
    R.toQ ⟨some (i, h, l)⟩ * R.toQ ⟨some (j, k, m)⟩ = z := by
  have hmul : (⟨some (i, h, l)⟩ : Rees0 R.I R.H R.Λ R.P) * ⟨some (j, k, m)⟩ =
      ⟨none⟩ := by
    apply Rees0.ext
    change (reesMul ⟨some (i, h, l)⟩ ⟨some (j, k, m)⟩).val = none
    simp [reesMul, hp]
  rw [← R.toQ_mul, hmul, R.toQ_none]

/-- Core of Lemma 3.4: any `GH(P)`-connected `(i, l)` is realized by an idempotent `DWalk`. -/
theorem ghAltPath_to_idem_dwalk (R : ReesRep z α) {i : R.I} {l : R.Λ}
    (p : GHAltPath R.P i l) :
    ∃ (μ : R.Λ) (ν : R.I)
      (w : DWalk z (R.toQ ⟨some (i, 1, μ)⟩) (R.toQ ⟨some (ν, 1, l)⟩)),
      R.P μ i = true ∧ R.P l ν = true ∧ w.AllIdem ∧
        w.prod = R.toQ ⟨some (i, 1, l)⟩ := by
  induction p with
  | edge i l h =>
    exact ⟨l, i, .single _ (R.toQ_ne i 1 l), h, h, reesRep_idem h, rfl⟩
  | step h1 h2 rest ih =>
    rename_i i j l1 m
    obtain ⟨μ, ν, w, hμ, hν, hidem, hprod⟩ := ih
    have hadj : R.toQ ⟨some (i, 1, l1)⟩ * R.toQ ⟨some (j, 1, μ)⟩ ≠ z := by
      rw [reesRep_mul_some_true h2]
      exact R.toQ_ne i (1 * 1) μ
    refine ⟨l1, ν, .cons (R.toQ_ne i 1 l1) hadj w, h1, hν, ⟨reesRep_idem h1, hidem⟩, ?_⟩
    simp only [DWalk.prod, hprod, reesRep_mul_some_true h2, one_mul]

/-- **Lemma 3.4 (Inactive block)**: `(i, 1, l)` with `κ(i) = κ(l)` is a product of an idempotent `DWalk`. -/
theorem lemma_3_4_inactive (R : ReesRep z α) {i : R.I} {l : R.Λ}
    (hκ : ghComp R.P (Sum.inl i) = ghComp R.P (Sum.inr l)) :
    ∃ (μ : R.Λ) (ν : R.I)
      (w : DWalk z (R.toQ ⟨some (i, 1, μ)⟩) (R.toQ ⟨some (ν, 1, l)⟩)),
      R.P μ i = true ∧ R.P l ν = true ∧ w.AllIdem ∧
        w.prod = R.toQ ⟨some (i, 1, l)⟩ :=
  let ⟨p⟩ := ghAltPath_of_eqv R.P_reg hκ
  ghAltPath_to_idem_dwalk R p

/-- **Lemma 3.4 (Left squeeze)**: `κ(i') = κ(i)` yields an idempotent `DWalk` `wL` with `wL.prod * (i, h, l) = (i', h, l)`. -/
theorem lemma_3_4_left (R : ReesRep z α) {i i' : R.I} (h : R.H) (l : R.Λ)
    (hκ : ghComp R.P (Sum.inl i') = ghComp R.P (Sum.inl i)) :
    ∃ (μ₀ μ : R.Λ) (ν : R.I)
      (w : DWalk z (R.toQ ⟨some (i', 1, μ₀)⟩) (R.toQ ⟨some (ν, 1, μ)⟩)),
      R.P μ i = true ∧ w.AllIdem ∧ w.prod = R.toQ ⟨some (i', 1, μ)⟩ ∧
        w.prod * R.toQ ⟨some (i, h, l)⟩ = R.toQ ⟨some (i', h, l)⟩ := by
  obtain ⟨μ, hμ⟩ := R.P_reg.2 i
  have hκ' : ghComp R.P (Sum.inl i') = ghComp R.P (Sum.inr μ) :=
    hκ.trans (ghComp_eq_of_P hμ).symm
  obtain ⟨μ₀, ν, w, _, _, hidem, hprod⟩ := lemma_3_4_inactive R hκ'
  refine ⟨μ₀, μ, ν, w, hμ, hidem, hprod, ?_⟩
  rw [hprod, reesRep_mul_some_true hμ, one_mul]

/-- **Lemma 3.4 (Right squeeze)**: `κ(l') = κ(l)` yields an idempotent `DWalk` `wR` with `(i, h, l) * wR.prod = (i, h, l')`. -/
theorem lemma_3_4_right (R : ReesRep z α) (i : R.I) (h : R.H) {l l' : R.Λ}
    (hκ : ghComp R.P (Sum.inr l') = ghComp R.P (Sum.inr l)) :
    ∃ (ν ν₀ : R.I) (μ : R.Λ)
      (w : DWalk z (R.toQ ⟨some (ν, 1, μ)⟩) (R.toQ ⟨some (ν₀, 1, l')⟩)),
      R.P l ν = true ∧ w.AllIdem ∧ w.prod = R.toQ ⟨some (ν, 1, l')⟩ ∧
        R.toQ ⟨some (i, h, l)⟩ * w.prod = R.toQ ⟨some (i, h, l')⟩ := by
  obtain ⟨ν, hν⟩ := R.P_reg.1 l
  have hκ' : ghComp R.P (Sum.inl ν) = ghComp R.P (Sum.inr l') :=
    (ghComp_eq_of_P hν).symm.trans hκ.symm
  obtain ⟨μ, ν₀, w, _, _, hidem, hprod⟩ := lemma_3_4_inactive R hκ'
  refine ⟨ν, ν₀, μ, w, hν, hidem, hprod, ?_⟩
  rw [hprod, reesRep_mul_some_true hν, mul_one]

end Lemma34

end DivisorCore
