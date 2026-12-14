import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

namespace DivisorCore

/-!
# Explicit Finite Groups (Lemmas 5.1 and 5.2)

1. Lemma 5.2 (`Unil`): Finite 2-group of path-truncated nilpotent units with faithful sequence recovery.
2. Lemma 5.1 (`UAlpha`): Finite unit group `H(1 + J) ≤ (𝔽₂[H * F_tag] / J³)ˣ` with collapse & faithfulness.
-/

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  rw [← two_mul, h, zero_mul]

theorem sum_ite_left {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) (f : α → ZMod 2) :
    (∑ a : α, (if a = a₀ then (1 : ZMod 2) else 0) * f a) = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

theorem sum_ite_right {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) (f : α → ZMod 2) :
    (∑ a : α, f a * (if a = a₀ then (1 : ZMod 2) else 0)) = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

theorem inv_mul_eq_one_iff' {H : Type*} [Group H] (a h : H) : a⁻¹ * h = 1 ↔ a = h := by
  constructor
  · intro heq
    calc a = a * 1 := (mul_one a).symm
      _ = a * (a⁻¹ * h) := by rw [heq]
      _ = h := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  · rintro rfl; exact inv_mul_cancel a

/-! ## Section 1. Lemma 5.2: Path-Truncated Nilpotent 2-Group `Unil` -/

theorem list_take_take {A : Type*} (w : List A) {i j : ℕ} (hij : i ≤ j) :
    (w.take j).take i = w.take i := by
  rw [List.take_take, Nat.min_eq_left hij]

theorem list_drop_take_add {A : Type*} : ∀ (w : List A) (i k : ℕ),
    (w.take (i + k)).drop i = (w.drop i).take k
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: t, i + 1, k => by
    rw [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    exact list_drop_take_add t i k

theorem list_drop_drop_add {A : Type*} : ∀ (w : List A) (i k : ℕ),
    (w.drop i).drop k = w.drop (i + k)
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: t, i + 1, k => by
    rw [Nat.succ_add, List.drop_succ_cons, List.drop_succ_cons]
    exact list_drop_drop_add t i k

def listsOfLen {A : Type} [Fintype A] [DecidableEq A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun a : A => (listsOfLen n).image (a :: ·)

theorem mem_listsOfLen {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {l : List A} :
    l ∈ listsOfLen n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [listsOfLen]
  | succ n ih =>
    cases l with
    | nil => simp [listsOfLen]
    | cons a t =>
      simp only [listsOfLen, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, List.cons.injEq, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨a', t', ht', rfl, rfl⟩; exact ih.mp ht'
      · intro h; exact ⟨a, t, ih.mpr h, rfl, rfl⟩

def nodupFinset (A : Type) [Fintype A] [DecidableEq A] : Finset (List A) :=
  ((Finset.range (Fintype.card A + 1)).biUnion listsOfLen).filter List.Nodup

theorem mem_nodupFinset {A : Type} [Fintype A] [DecidableEq A] {l : List A} :
    l ∈ nodupFinset A ↔ l.Nodup := by
  simp only [nodupFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_listsOfLen, and_iff_right_iff_imp]
  intro hnd
  refine ⟨l.length, ?_, rfl⟩
  have h1 : l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : l.toFinset.card ≤ Fintype.card A := Finset.card_le_univ _
  omega

def convMul {A : Type} (f g : List A → ZMod 2) (w : List A) : ZMod 2 :=
  ∑ k : Fin (w.length + 1), f (w.take k.1) * g (w.drop k.1)

theorem convMul_assoc {A : Type} (f g h : List A → ZMod 2) (w : List A) :
    convMul (convMul f g) h w = convMul f (convMul g h) w := by
  unfold convMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_sigma' (Finset.univ : Finset (Fin (w.length + 1))) (fun _ => Finset.univ)]
  rw [Finset.sum_sigma' (Finset.univ : Finset (Fin (w.length + 1))) (fun _ => Finset.univ)]
  refine Finset.sum_nbij'
    (fun p => ⟨⟨p.2.1, by
        have h1 := p.2.2; have h2 := p.1.2
        have h3 : (w.take p.1.1).length = p.1.1 := List.length_take_of_le (by omega)
        omega⟩,
      ⟨p.1.1 - p.2.1, by
        have h1 := p.2.2; have h2 := p.1.2
        have h3 : (w.take p.1.1).length = p.1.1 := List.length_take_of_le (by omega)
        have h4 : (w.drop p.2.1).length = w.length - p.2.1 := List.length_drop
        have hle : p.2.1 ≤ p.1.1 := by omega
        have hp1le : p.1.1 ≤ w.length := by omega
        rw [List.length_drop]
        exact Nat.lt_succ_of_le (Nat.sub_le_sub_right hp1le _)⟩⟩)
    (fun q => ⟨⟨q.1.1 + q.2.1, by
        have h1 := q.1.2; have h2 := q.2.2
        have h4 : (w.drop q.1.1).length = w.length - q.1.1 := List.length_drop
        omega⟩,
      ⟨q.1.1, by
        have h1 := q.1.2; have h2 := q.2.2
        have h4 : (w.drop q.1.1).length = w.length - q.1.1 := List.length_drop
        have h3 : (w.take (q.1.1 + q.2.1)).length = q.1.1 + q.2.1 :=
          List.length_take_of_le (by omega)
        have hq2 : q.2.1 < w.length - q.1.1 + 1 := by
          simpa [List.length_drop] using q.2.2
        have hle : q.1.1 + q.2.1 ≤ w.length := by omega
        rw [h3]
        omega⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _)
    (fun p _ => by
      have h1 := p.2.2; have h2 := p.1.2
      have h3 : (w.take p.1.1).length = p.1.1 := List.length_take_of_le (by omega)
      refine Sigma.ext (Fin.ext (by dsimp; omega)) ?_
      have hle : p.2.1 ≤ p.1.1 := by omega
      have hAB : p.2.1 + (p.1.1 - p.2.1) = p.1.1 := by omega
      exact (Fin.heq_ext_iff (by simp [hAB])).mpr (by simp))
    (fun q _ => by
      refine Sigma.ext (Fin.ext (by dsimp)) ?_
      have hAB : q.1.1 + q.2.1 - q.2.1 = q.1.1 := by omega
      exact (Fin.heq_ext_iff (by simp [hAB])).mpr (by simp))
    (fun p _ => by
      have h1 := p.2.2; have h2 := p.1.2
      have h3 : (w.take p.1.1).length = p.1.1 := List.length_take_of_le (by omega)
      have hij : p.2.1 ≤ p.1.1 := by omega
      have hsum : p.2.1 + (p.1.1 - p.2.1) = p.1.1 := by omega
      dsimp
      rw [list_take_take w hij, ← list_drop_take_add w p.2.1 (p.1.1 - p.2.1),
        list_drop_drop_add w p.2.1 (p.1.1 - p.2.1), hsum])

def convOne {A : Type} (w : List A) : ZMod 2 :=
  if w = [] then 1 else 0

theorem convMul_one_left {A : Type} (f : List A → ZMod 2) (w : List A) :
    convMul convOne f w = f w := by
  unfold convMul convOne
  rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
  · simp
  · intro k _ hk
    have hne : w.take k.1 ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      have h1 : (w.take k.1).length = k.1 := List.length_take_of_le (by omega)
      rw [h1] at hlen
      exact hk (Fin.ext hlen)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem convMul_one_right {A : Type} (f : List A → ZMod 2) (w : List A) :
    convMul f convOne w = f w := by
  unfold convMul convOne
  rw [Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self _⟩]
  · simp
  · intro k _ hk
    have hne : w.drop k.1 ≠ [] := by
      intro hnil
      have hkge : w.length ≤ k.1 := List.drop_eq_nil_iff.mp hnil
      have hkle : k.1 ≤ w.length := Nat.lt_succ_iff.mp k.2
      exact hk (Fin.ext (le_antisymm hkle hkge))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

def convInv {A : Type} (f : List A → ZMod 2) (w : List A) : ZMod 2 :=
  if h : w.length = 0 then 1
  else ∑ k : Fin w.length, f (w.take (k.1 + 1)) * convInv f (w.drop (k.1 + 1))
termination_by w.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem convMul_inv_right {A : Type} {f : List A → ZMod 2} (hf : f [] = 1) (w : List A) :
    convMul f (convInv f) w = convOne w := by
  unfold convMul convOne
  cases hw : w.length with
  | zero =>
    have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil
    simp [convInv, hf]
  | succ m =>
    have hne : w ≠ [] := by intro h; subst h; simp at hw
    rw [if_neg hne]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, hf, one_mul, Fin.val_succ]
    have hinv : convInv f w =
        ∑ k : Fin w.length, f (w.take (k.1 + 1)) * convInv f (w.drop (k.1 + 1)) := by
      conv_lhs => unfold convInv
      simp [hw]
    have hsum : (∑ x : Fin (m + 1),
        f (w.take (x.1 + 1)) * convInv f (w.drop (x.1 + 1))) = convInv f w := by
      rw [← hw]
      exact hinv.symm
    rw [hsum]
    exact zmod2_add_self _

/-- Path-truncated nilpotent 2-group `Unil(L)` for any prefix/suffix-closed finite language `L`. -/
@[ext]
structure Unil {A : Type} (L : Finset (List A)) where
  fn : { w : List A // w ∈ L } → ZMod 2
  eval_nil : ∀ h : [] ∈ L, fn ⟨[], h⟩ = 1

instance {A : Type} [DecidableEq A] (L : Finset (List A)) : Fintype (Unil L) :=
  Fintype.ofEquiv
    { fn : { w : List A // w ∈ L } → ZMod 2 // ∀ h : [] ∈ L, fn ⟨[], h⟩ = 1 }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def Unil.ext0 {A : Type} [DecidableEq A] {L : Finset (List A)} (x : Unil L) (w : List A) : ZMod 2 :=
  if h : w ∈ L then x.fn ⟨w, h⟩ else 0

theorem Unil.ext0_mem {A : Type} [DecidableEq A] {L : Finset (List A)} (x : Unil L)
    {w : List A} (hw : w ∈ L) : x.ext0 w = x.fn ⟨w, hw⟩ :=
  dif_pos hw

structure LangClosed {A : Type} (L : Finset (List A)) : Prop where
  nil_mem : [] ∈ L
  append_mem : ∀ {u v : List A}, u ++ v ∈ L → u ∈ L ∧ v ∈ L

theorem LangClosed.take_mem {A : Type} {L : Finset (List A)} (hL : LangClosed L)
    {w : List A} (hw : w ∈ L) (k : ℕ) : w.take k ∈ L :=
  (hL.append_mem (by rwa [List.take_append_drop])).1

theorem LangClosed.drop_mem {A : Type} {L : Finset (List A)} (hL : LangClosed L)
    {w : List A} (hw : w ∈ L) (k : ℕ) : w.drop k ∈ L :=
  (hL.append_mem (by rwa [List.take_append_drop])).2

def unilMul {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    (x y : Unil L) : Unil L where
  fn w := convMul x.ext0 y.ext0 w.1
  eval_nil h := by
    simp [convMul, Unil.ext0_mem x h, Unil.ext0_mem y h, x.eval_nil h, y.eval_nil h]

def unilOne {A : Type} [DecidableEq A] {L : Finset (List A)} : Unil L where
  fn w := convOne w.1
  eval_nil _ := by simp [convOne]

def unilInv {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    (x : Unil L) : Unil L where
  fn w := convInv x.ext0 w.1
  eval_nil _ := by unfold convInv; simp

theorem unilMul_ext0 {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    (x y : Unil L) {w : List A} (hw : w ∈ L) :
    (unilMul hL x y).ext0 w = convMul x.ext0 y.ext0 w :=
  dif_pos hw

theorem unilMul_assoc {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    (x y z : Unil L) :
    unilMul hL (unilMul hL x y) z = unilMul hL x (unilMul hL y z) := by
  ext ⟨w, hw⟩
  change convMul (unilMul hL x y).ext0 z.ext0 w = convMul x.ext0 (unilMul hL y z).ext0 w
  have hleft : convMul (unilMul hL x y).ext0 z.ext0 w =
      convMul (convMul x.ext0 y.ext0) z.ext0 w := by
    unfold convMul
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [unilMul_ext0 hL x y (hL.take_mem hw k.1)]
    rfl
  have hright : convMul x.ext0 (unilMul hL y z).ext0 w =
      convMul x.ext0 (convMul y.ext0 z.ext0) w := by
    unfold convMul
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [unilMul_ext0 hL y z (hL.drop_mem hw k.1)]
    rfl
  rw [hleft, hright, convMul_assoc]

theorem unilMul_one_left {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    (x : Unil L) : unilMul hL unilOne x = x := by
  ext ⟨w, hw⟩
  change convMul (unilOne (L := L)).ext0 x.ext0 w = x.fn ⟨w, hw⟩
  have h : convMul (unilOne (L := L)).ext0 x.ext0 w = convMul convOne x.ext0 w := by
    unfold convMul
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Unil.ext0_mem _ (hL.take_mem hw k.1)]; rfl
  rw [h, convMul_one_left, Unil.ext0_mem x hw]

theorem unilMul_one_right {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    (x : Unil L) : unilMul hL x unilOne = x := by
  ext ⟨w, hw⟩
  change convMul x.ext0 (unilOne (L := L)).ext0 w = x.fn ⟨w, hw⟩
  have h : convMul x.ext0 (unilOne (L := L)).ext0 w = convMul x.ext0 convOne w := by
    unfold convMul
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Unil.ext0_mem _ (hL.drop_mem hw k.1)]; rfl
  rw [h, convMul_one_right, Unil.ext0_mem x hw]

theorem unilMul_inv_right {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    (x : Unil L) : unilMul hL x (unilInv hL x) = unilOne := by
  ext ⟨w, hw⟩
  change convMul x.ext0 (unilInv hL x).ext0 w = convOne w
  have h : convMul x.ext0 (unilInv hL x).ext0 w = convMul x.ext0 (convInv x.ext0) w := by
    unfold convMul
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Unil.ext0_mem _ (hL.drop_mem hw k.1)]; rfl
  rw [h, convMul_inv_right (by rw [Unil.ext0_mem x hL.nil_mem, x.eval_nil hL.nil_mem])]

def unilGroup {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L) :
    Group (Unil L) where
  mul := unilMul hL
  mul_assoc := unilMul_assoc hL
  one := unilOne
  one_mul := unilMul_one_left hL
  mul_one := unilMul_one_right hL
  inv := unilInv hL
  inv_mul_cancel x := by
    have hx : x = unilInv hL (unilInv hL x) := by
      calc x = unilMul hL x unilOne := (unilMul_one_right hL x).symm
        _ = unilMul hL x (unilMul hL (unilInv hL x) (unilInv hL (unilInv hL x))) := by
            rw [unilMul_inv_right hL (unilInv hL x)]
        _ = unilMul hL (unilMul hL x (unilInv hL x)) (unilInv hL (unilInv hL x)) :=
            (unilMul_assoc hL _ _ _).symm
        _ = unilMul hL unilOne (unilInv hL (unilInv hL x)) := by rw [unilMul_inv_right hL x]
        _ = unilInv hL (unilInv hL x) := unilMul_one_left hL _
    calc unilMul hL (unilInv hL x) x
        = unilMul hL (unilInv hL x) (unilInv hL (unilInv hL x)) := by rw [← hx]
      _ = unilOne := unilMul_inv_right hL (unilInv hL x)

def unilGen {A : Type} [DecidableEq A] {L : Finset (List A)} (a : A) : Unil L where
  fn w := if w.1 = [] ∨ w.1 = [a] then 1 else 0
  eval_nil _ := by simp

theorem unil_list_prod_eval {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L) :
    ∀ (s : List A) (w : { w : List A // w ∈ L }), s.length ≤ w.1.length →
      (@List.prod (Unil L) (unilGroup hL).toMonoid.toMul (unilGroup hL).toMonoid.toOne
        (s.map unilGen)).fn w =
        if w.1 = s then 1 else 0 := by
  letI : Group (Unil L) := unilGroup hL
  intro s
  induction s with
  | nil =>
    intro w _
    change convOne w.1 = if w.1 = [] then 1 else 0
    rfl
  | cons a t ih =>
    intro ⟨w, hw⟩ hlen
    cases w with
    | nil => simp at hlen
    | cons b w' =>
      change convMul (unilGen (L := L) a).ext0 ((t.map (unilGen (L := L))).prod).ext0 (b :: w') =
        if b :: w' = a :: t then 1 else 0
      unfold convMul
      rw [Fin.sum_univ_succ]
      have h0 : ((t.map (unilGen (L := L))).prod).ext0 (b :: w') = 0 := by
        have hlen_t : t.length ≤ (b :: w').length := by
          have h : t.length + 1 ≤ w'.length + 1 := by simpa using hlen
          simp only [List.length_cons]
          omega
        rw [Unil.ext0_mem _ hw, ih ⟨b :: w', hw⟩ (by simpa using hlen_t)]
        have hne : b :: w' ≠ t := by
          intro heq
          have hlen1 : t.length ≤ w'.length := by
            have h : t.length + 1 ≤ w'.length + 1 := by simpa using hlen
            omega
          have hlen2 : t.length = w'.length + 1 := by
            simpa using (congrArg List.length heq).symm
          omega
        simp [hne]
      simp only [Fin.val_zero, List.take_zero, List.drop_zero, h0, mul_zero, zero_add]
      have hrest : ∑ j : Fin w'.length,
          (unilGen (L := L) a).ext0 ((b :: w').take (j.1 + 2)) *
          ((t.map (unilGen (L := L))).prod).ext0 ((b :: w').drop (j.1 + 2)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Unil.ext0_mem _ (hL.take_mem hw (j.1 + 2))]
        have hlen2 : ((b :: w').take (j.1 + 2)).length = j.1 + 2 :=
          List.length_take_of_le (by simp)
        have hne1 : (b :: w').take (j.1 + 2) ≠ [] := by
          intro h; rw [h] at hlen2; simp at hlen2
        have hne2 : (b :: w').take (j.1 + 2) ≠ [a] := by
          intro h; rw [h] at hlen2; simp at hlen2
        have hw'ne : w' ≠ [] := by
          intro h
          subst h
          exact Nat.not_lt_zero _ j.2
        simp [unilGen, hne1, hne2, hw'ne]
      rw [show (b :: w').length = w'.length + 1 from rfl]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_succ]
      rw [hrest]
      simp only [add_zero]
      have h1_mem : [b] ∈ L := hL.take_mem hw 1
      have hw'_mem : w' ∈ L := hL.drop_mem hw 1
      have htake1 : (b :: w').take 1 = [b] := rfl
      have hdrop1 : (b :: w').drop 1 = w' := rfl
      simp only [Fin.val_zero, zero_add]
      rw [htake1, hdrop1, Unil.ext0_mem _ h1_mem, Unil.ext0_mem _ hw'_mem]
      rw [ih ⟨w', hw'_mem⟩ (by simp at hlen; omega)]
      simp only [unilGen, List.cons_ne_nil, false_or, List.cons.injEq, and_true]
      by_cases hba : b = a <;> by_cases hwt : w' = t <;> simp [hba, hwt]

theorem unil_prod_injective {A : Type} [DecidableEq A] {L : Finset (List A)} (hL : LangClosed L)
    {s₁ s₂ : List A} (hs₁ : s₁ ∈ L) (hs₂ : s₂ ∈ L)
    (heq : @List.prod (Unil L) (unilGroup hL).toMonoid.toMul (unilGroup hL).toMonoid.toOne
             (s₁.map unilGen) =
           @List.prod (Unil L) (unilGroup hL).toMonoid.toMul (unilGroup hL).toMonoid.toOne
             (s₂.map unilGen)) :
    s₁ = s₂ := by
  rcases Nat.le_total s₁.length s₂.length with hle | hle
  · have h := congrArg (fun x : Unil L => x.fn ⟨s₂, hs₂⟩) heq
    rw [unil_list_prod_eval hL s₁ ⟨s₂, hs₂⟩ hle,
        unil_list_prod_eval hL s₂ ⟨s₂, hs₂⟩ le_rfl] at h
    simp only [↓reduceIte] at h
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h
    exact absurd h (by decide)
  · have h := congrArg (fun x : Unil L => x.fn ⟨s₁, hs₁⟩) heq
    rw [unil_list_prod_eval hL s₁ ⟨s₁, hs₁⟩ le_rfl,
        unil_list_prod_eval hL s₂ ⟨s₁, hs₁⟩ hle] at h
    simp only [↓reduceIte] at h
    by_contra hne
    rw [if_neg hne] at h
    exact absurd h (by decide)

theorem nodupFinset_closed (A : Type) [Fintype A] [DecidableEq A] :
    LangClosed (nodupFinset A) where
  nil_mem := mem_nodupFinset.mpr List.nodup_nil
  append_mem := by
    intro u v huv
    rw [mem_nodupFinset] at huv ⊢
    rw [mem_nodupFinset]
    exact ⟨(List.nodup_append.mp huv).1, (List.nodup_append.mp huv).2.1⟩

/-! ## Section 2. Lemma 5.1: Truncated 𝔽₂-Algebra Unit Group `UAlpha` -/

theorem sum_group_reassoc {H : Type} [Group H] [Fintype H]
    (F : H → H → H → ZMod 2) (h : H) :
    (∑ a : H, ∑ b : H, F b (b⁻¹ * a) (a⁻¹ * h)) =
    (∑ b : H, ∑ c : H, F b c (c⁻¹ * (b⁻¹ * h))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun a => by
    simp [Equiv.coe_mulLeft, mul_assoc]

@[ext]
structure TruncAlg (H K : Type) where
  d0 : H → ZMod 2
  d1 : H × K × H → ZMod 2
  d2 : H × K × H × K × H → ZMod 2

instance {H K : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] :
    Fintype (TruncAlg H K) :=
  Fintype.ofEquiv
    ((H → ZMod 2) × (H × K × H → ZMod 2) × (H × K × H × K × H → ZMod 2))
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun x => (x.d0, x.d1, x.d2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def truncAdd {H K : Type} (x y : TruncAlg H K) : TruncAlg H K where
  d0 h := x.d0 h + y.d0 h
  d1 p := x.d1 p + y.d1 p
  d2 p := x.d2 p + y.d2 p

def truncOne {H K : Type} [One H] [DecidableEq H] : TruncAlg H K where
  d0 h := if h = 1 then 1 else 0
  d1 _ := 0
  d2 _ := 0

def truncMul {H K : Type} [Group H] [Fintype H] (x y : TruncAlg H K) : TruncAlg H K where
  d0 h := ∑ a : H, x.d0 a * y.d0 (a⁻¹ * h)
  d1 p :=
    (∑ a : H, x.d0 a * y.d1 (a⁻¹ * p.1, p.2.1, p.2.2)) +
    (∑ b : H, x.d1 (p.1, p.2.1, b) * y.d0 (b⁻¹ * p.2.2))
  d2 p :=
    (∑ a : H, x.d0 a * y.d2 (a⁻¹ * p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) +
    (∑ b : H, x.d1 (p.1, p.2.1, b) * y.d1 (b⁻¹ * p.2.2.1, p.2.2.2.1, p.2.2.2.2)) +
    (∑ c : H, x.d2 (p.1, p.2.1, p.2.2.1, p.2.2.2.1, c) * y.d0 (c⁻¹ * p.2.2.2.2))

theorem truncMul_assoc {H K : Type} [Group H] [Fintype H] (x y z : TruncAlg H K) :
    truncMul (truncMul x y) z = truncMul x (truncMul y z) := by
  ext h
  · -- d0
    simp only [truncMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact sum_group_reassoc (fun b c d => x.d0 b * (y.d0 c * z.d0 d)) h
  · -- d1
    rcases h with ⟨h0, k, h1⟩
    simp only [truncMul, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have s1 := sum_group_reassoc (fun b c d => x.d0 b * (y.d0 c * z.d1 (d, k, h1))) h0
    have s2 : (∑ a : H, ∑ b : H, x.d0 b * (y.d1 (b⁻¹ * h0, k, a) * z.d0 (a⁻¹ * h1))) =
        (∑ b : H, ∑ a : H, x.d0 b * (y.d1 (b⁻¹ * h0, k, a) * z.d0 (a⁻¹ * h1))) := Finset.sum_comm
    have s3 := sum_group_reassoc (fun b c d => x.d1 (h0, k, b) * (y.d0 c * z.d0 d)) h1
    rw [s1, s2, s3, add_assoc]
  · -- d2
    rcases h with ⟨h0, k1, h1, k2, h2⟩
    simp only [truncMul, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    have t1 := sum_group_reassoc
      (fun b c d => x.d0 b * (y.d0 c * z.d2 (d, k1, h1, k2, h2))) h0
    have t2 : (∑ a : H, ∑ b : H,
        x.d0 b * (y.d1 (b⁻¹ * h0, k1, a) * z.d1 (a⁻¹ * h1, k2, h2))) =
      (∑ b : H, ∑ a : H,
        x.d0 b * (y.d1 (b⁻¹ * h0, k1, a) * z.d1 (a⁻¹ * h1, k2, h2))) := Finset.sum_comm
    have t3 := sum_group_reassoc
      (fun b c d => x.d1 (h0, k1, b) * (y.d0 c * z.d1 (d, k2, h2))) h1
    have t4 : (∑ a : H, ∑ b : H,
        x.d0 b * (y.d2 (b⁻¹ * h0, k1, h1, k2, a) * z.d0 (a⁻¹ * h2))) =
      (∑ b : H, ∑ a : H,
        x.d0 b * (y.d2 (b⁻¹ * h0, k1, h1, k2, a) * z.d0 (a⁻¹ * h2))) := Finset.sum_comm
    have t5 : (∑ a : H, ∑ b : H,
        x.d1 (h0, k1, b) * (y.d1 (b⁻¹ * h1, k2, a) * z.d0 (a⁻¹ * h2))) =
      (∑ b : H, ∑ a : H,
        x.d1 (h0, k1, b) * (y.d1 (b⁻¹ * h1, k2, a) * z.d0 (a⁻¹ * h2))) := Finset.sum_comm
    have t6 := sum_group_reassoc
      (fun b c d => x.d2 (h0, k1, h1, k2, b) * (y.d0 c * z.d0 d)) h2
    rw [t1, t2, t3, t4, t5, t6]
    abel

theorem truncMul_one_left {H K : Type} [Group H] [Fintype H] [DecidableEq H] (x : TruncAlg H K) :
    truncMul truncOne x = x := by
  ext p
  · change (∑ a : H, (if a = 1 then (1 : ZMod 2) else 0) * x.d0 (a⁻¹ * p)) = x.d0 p
    rw [sum_ite_left 1 (fun a => x.d0 (a⁻¹ * p))]; simp
  · rcases p with ⟨h0, k, h1⟩
    simp only [truncMul, truncOne, zero_mul, Finset.sum_const_zero, add_zero]
    rw [sum_ite_left 1 (fun a => x.d1 (a⁻¹ * h0, k, h1))]; simp
  · rcases p with ⟨h0, k1, h1, k2, h2⟩
    simp only [truncMul, truncOne, zero_mul, Finset.sum_const_zero, add_zero]
    rw [sum_ite_left 1 (fun a => x.d2 (a⁻¹ * h0, k1, h1, k2, h2))]; simp

theorem truncMul_one_right {H K : Type} [Group H] [Fintype H] [DecidableEq H] (x : TruncAlg H K) :
    truncMul x truncOne = x := by
  ext p
  · change (∑ a : H, x.d0 a * (if a⁻¹ * p = 1 then (1 : ZMod 2) else 0)) = x.d0 p
    simp_rw [inv_mul_eq_one_iff']
    exact sum_ite_right p x.d0
  · rcases p with ⟨h0, k, h1⟩
    simp only [truncMul, truncOne, mul_zero, Finset.sum_const_zero, zero_add]
    simp_rw [inv_mul_eq_one_iff']
    exact sum_ite_right h1 (fun b => x.d1 (h0, k, b))
  · rcases p with ⟨h0, k1, h1, k2, h2⟩
    simp only [truncMul, truncOne, mul_zero, Finset.sum_const_zero, zero_add]
    simp_rw [inv_mul_eq_one_iff']
    exact sum_ite_right h2 (fun c => x.d2 (h0, k1, h1, k2, c))

theorem truncMul_add_left {H K : Type} [Group H] [Fintype H] (x y z : TruncAlg H K) :
    truncMul (truncAdd x y) z = truncAdd (truncMul x z) (truncMul y z) := by
  ext p <;> simp only [truncMul, truncAdd, add_mul, Finset.sum_add_distrib] <;> abel

theorem truncMul_add_right {H K : Type} [Group H] [Fintype H] (x y z : TruncAlg H K) :
    truncMul x (truncAdd y z) = truncAdd (truncMul x y) (truncMul x z) := by
  ext p <;> simp only [truncMul, truncAdd, mul_add, Finset.sum_add_distrib] <;> abel

theorem truncAdd_self {H K : Type} (x : TruncAlg H K) :
    truncAdd x x = ⟨0, 0, 0⟩ := by
  ext p <;> exact zmod2_add_self _

theorem truncAdd_zero_right {H K : Type} (x : TruncAlg H K) :
    truncAdd x ⟨0, 0, 0⟩ = x := by
  ext p <;> exact add_zero _

theorem truncMul_cube_zero {H K : Type} [Group H] [Fintype H] {z : TruncAlg H K}
    (hz : z.d0 = 0) :
    truncMul (truncMul z z) z = ⟨0, 0, 0⟩ := by
  ext p <;> simp [truncMul, hz]

theorem trunc_one_plus_inv {H K : Type} [Group H] [Fintype H] [DecidableEq H]
    {z : TruncAlg H K} (hz : z.d0 = 0) :
    truncMul (truncAdd (truncAdd truncOne z) (truncMul z z)) (truncAdd truncOne z) = truncOne := by
  rw [truncMul_add_right, truncMul_add_left, truncMul_add_left,
      truncMul_add_left, truncMul_add_left]
  rw [truncMul_one_right, truncMul_one_right, truncMul_one_right,
      truncMul_one_left, truncMul_cube_zero hz]
  ext p
  · simp only [truncAdd, truncMul, hz, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
  · simp only [truncAdd, Pi.zero_apply, add_zero]
    calc (truncOne (H := H) (K := K)).d1 p + z.d1 p + (truncMul z z).d1 p +
        (z.d1 p + (truncMul z z).d1 p)
        = (truncOne (H := H) (K := K)).d1 p + (z.d1 p + z.d1 p) +
          ((truncMul z z).d1 p + (truncMul z z).d1 p) := by abel
      _ = (truncOne (H := H) (K := K)).d1 p := by rw [zmod2_add_self, zmod2_add_self]; simp
  · simp only [truncAdd, Pi.zero_apply, add_zero]
    calc (truncOne (H := H) (K := K)).d2 p + z.d2 p + (truncMul z z).d2 p +
        (z.d2 p + (truncMul z z).d2 p)
        = (truncOne (H := H) (K := K)).d2 p + (z.d2 p + z.d2 p) +
          ((truncMul z z).d2 p + (truncMul z z).d2 p) := by abel
      _ = (truncOne (H := H) (K := K)).d2 p := by rw [zmod2_add_self, zmod2_add_self]; simp

def embH {H K : Type} [DecidableEq H] (h : H) : TruncAlg H K where
  d0 g := if g = h then 1 else 0
  d1 _ := 0
  d2 _ := 0

theorem embH_mul {H K : Type} [Group H] [Fintype H] [DecidableEq H] (h₁ h₂ : H) :
    truncMul (embH (K := K) h₁) (embH h₂) = embH (h₁ * h₂) := by
  ext p
  · change (∑ a : H, (if a = h₁ then (1 : ZMod 2) else 0) *
      (if a⁻¹ * p = h₂ then 1 else 0)) = if p = h₁ * h₂ then 1 else 0
    rw [sum_ite_left h₁ (fun a => if a⁻¹ * p = h₂ then 1 else 0)]
    have hiff : h₁⁻¹ * p = h₂ ↔ p = h₁ * h₂ := by
      constructor
      · intro h; rw [← h, mul_inv_cancel_left]
      · rintro rfl; simp
    simp [hiff]
  · simp [truncMul, embH]
  · simp [truncMul, embH]

theorem embH_one {H K : Type} [One H] [DecidableEq H] :
    embH (H := H) (K := K) 1 = truncOne := rfl

/-- Finite unit group `U_α = H(1 + J_α) ≤ (𝔽₂[H * F_tag] / J_α³)ˣ`. -/
@[ext]
structure UAlpha (H K : Type) [DecidableEq H] where
  alg : TruncAlg H K
  deg0 : H
  d0_eq : alg.d0 = fun g => if g = deg0 then 1 else 0

instance {H K : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] :
    Fintype (UAlpha H K) :=
  Fintype.ofEquiv
    { p : TruncAlg H K × H // p.1.d0 = fun g => if g = p.2 then 1 else 0 }
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨(x.alg, x.deg0), x.d0_eq⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def uAlphaMul {H K : Type} [Group H] [Fintype H] [DecidableEq H]
    (x y : UAlpha H K) : UAlpha H K where
  alg := truncMul x.alg y.alg
  deg0 := x.deg0 * y.deg0
  d0_eq := by
    funext g
    change (∑ a : H, x.alg.d0 a * y.alg.d0 (a⁻¹ * g)) = if g = x.deg0 * y.deg0 then 1 else 0
    rw [x.d0_eq, y.d0_eq, sum_ite_left x.deg0 (fun a => if a⁻¹ * g = y.deg0 then 1 else 0)]
    have hiff : x.deg0⁻¹ * g = y.deg0 ↔ g = x.deg0 * y.deg0 := by
      constructor
      · intro h; rw [← h, mul_inv_cancel_left]
      · rintro rfl; simp
    simp [hiff]

def uAlphaOne {H K : Type} [One H] [DecidableEq H] : UAlpha H K where
  alg := truncOne
  deg0 := 1
  d0_eq := rfl

def uAlphaInv {H K : Type} [Group H] [Fintype H] [DecidableEq H]
    (x : UAlpha H K) : UAlpha H K :=
  let y := truncMul (embH x.deg0⁻¹) x.alg
  let z : TruncAlg H K := ⟨0, y.d1, y.d2⟩
  { alg := truncMul (truncAdd (truncAdd truncOne z) (truncMul z z)) (embH x.deg0⁻¹)
    deg0 := x.deg0⁻¹
    d0_eq := by
      funext g
      have hz0 : z.d0 = 0 := rfl
      simp only [truncMul, truncAdd, truncOne, embH, hz0, Pi.zero_apply, add_zero, zero_mul,
        Finset.sum_const_zero]
      rw [sum_ite_left 1 (fun a => if a⁻¹ * g = x.deg0⁻¹ then 1 else 0)]
      simp }

theorem uAlpha_ext_alg {H K : Type} [DecidableEq H] {x y : UAlpha H K}
    (h : x.alg = y.alg) : x = y := by
  have hd : x.deg0 = y.deg0 := by
    have h0 := congrFun (x.d0_eq.symm.trans ((congrArg TruncAlg.d0 h).trans y.d0_eq)) x.deg0
    simp only [↓reduceIte] at h0
    by_contra hne
    rw [if_neg hne] at h0
    exact absurd h0 (by decide)
  cases x; cases y; simp only at h hd; subst h; subst hd; rfl

instance {H K : Type} [Group H] [Fintype H] [DecidableEq H] : Group (UAlpha H K) where
  mul := uAlphaMul
  mul_assoc x y z := uAlpha_ext_alg (truncMul_assoc x.alg y.alg z.alg)
  one := uAlphaOne
  one_mul x := uAlpha_ext_alg (truncMul_one_left x.alg)
  mul_one x := uAlpha_ext_alg (truncMul_one_right x.alg)
  inv := uAlphaInv
  inv_mul_cancel x := by
    apply uAlpha_ext_alg
    change truncMul (truncMul (truncAdd (truncAdd truncOne _) (truncMul _ _)) (embH x.deg0⁻¹))
      x.alg = truncOne
    rw [truncMul_assoc]
    let y := truncMul (embH x.deg0⁻¹) x.alg
    let z : TruncAlg H K := ⟨0, y.d1, y.d2⟩
    have hy0 : y.d0 = (truncOne (H := H) (K := K)).d0 := by
      funext g
      change (∑ a : H, (if a = x.deg0⁻¹ then (1 : ZMod 2) else 0) * x.alg.d0 (a⁻¹ * g)) =
        if g = 1 then 1 else 0
      rw [x.d0_eq, sum_ite_left x.deg0⁻¹ (fun a => if a⁻¹ * g = x.deg0 then 1 else 0)]
      simp
    have hy_eq : y = truncAdd truncOne z := by
      ext p
      · simp [z, truncAdd, hy0]
      · simp [z, truncAdd, truncOne]
      · simp [z, truncAdd, truncOne]
    change truncMul (truncAdd (truncAdd truncOne z) (truncMul z z)) y = truncOne
    rw [hy_eq]
    exact trunc_one_plus_inv rfl

@[simp] theorem uAlpha_mul_def {H K : Type} [Group H] [Fintype H] [DecidableEq H]
    (x y : UAlpha H K) : x * y = uAlphaMul x y := rfl

def yGen {H K : Type} [One H] [DecidableEq H] [DecidableEq K] (k : K) : TruncAlg H K where
  d0 _ := 0
  d1 p := if p = (1, k, 1) then 1 else 0
  d2 _ := 0

def onePlusY {H K : Type} [One H] [DecidableEq H] [DecidableEq K] (k : K) : UAlpha H K where
  alg := truncAdd truncOne (yGen k)
  deg0 := 1
  d0_eq := by funext g; simp [truncAdd, truncOne, yGen]

def onePlusYInv {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k : K) : UAlpha H K where
  alg := truncAdd (truncAdd truncOne (yGen k)) (truncMul (yGen k) (yGen k))
  deg0 := 1
  d0_eq := by funext g; simp [truncAdd, truncOne, truncMul, yGen]

theorem onePlusYInv_mul_onePlusY {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k : K) : onePlusYInv (H := H) k * onePlusY k = 1 := by
  apply uAlpha_ext_alg
  exact trunc_one_plus_inv (z := yGen k) rfl

theorem onePlusY_mul_onePlusYInv {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k : K) : onePlusY (H := H) k * onePlusYInv k = 1 := by
  have h := onePlusYInv_mul_onePlusY (H := H) k
  have hinv : (onePlusYInv (H := H) k)⁻¹ = onePlusY k :=
    mul_eq_one_iff_inv_eq.mp h
  rw [← hinv, inv_mul_cancel]

def uAlphaH {H K : Type} [DecidableEq H] (h : H) : UAlpha H K where
  alg := embH h
  deg0 := h
  d0_eq := rfl

theorem uAlphaH_mul {H K : Type} [Group H] [Fintype H] [DecidableEq H] (h₁ h₂ : H) :
    uAlphaH (K := K) h₁ * uAlphaH h₂ = uAlphaH (h₁ * h₂) :=
  uAlpha_ext_alg (embH_mul h₁ h₂)

/-- Encoding `u_α(κ₁, h, κ₂) = (1 + Y_{κ₁}) h (1 + Y_{κ₂} + Y_{κ₂}²)` in `U_α`. -/
def uAlphaEnc {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k₁ : K) (h : H) (k₂ : K) : UAlpha H K :=
  onePlusY k₁ * uAlphaH h * onePlusYInv k₂

/-- Lemma 5.1(ii) Collapse formula. -/
theorem uAlphaEnc_mul {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k₁ k₂ k₃ : K) (h₁ h₂ : H) :
    uAlphaEnc k₁ h₁ k₂ * uAlphaEnc k₂ h₂ k₃ = uAlphaEnc k₁ (h₁ * h₂) k₃ := by
  unfold uAlphaEnc
  calc onePlusY k₁ * uAlphaH h₁ * onePlusYInv k₂ * (onePlusY k₂ * uAlphaH h₂ * onePlusYInv k₃)
      = onePlusY k₁ * uAlphaH h₁ * (onePlusYInv k₂ * onePlusY k₂) * uAlphaH h₂ * onePlusYInv k₃ := by
          simp only [mul_assoc]
    _ = onePlusY k₁ * (uAlphaH h₁ * uAlphaH h₂) * onePlusYInv k₃ := by
          rw [onePlusYInv_mul_onePlusY, mul_one]; simp only [mul_assoc]
    _ = onePlusY k₁ * uAlphaH (h₁ * h₂) * onePlusYInv k₃ := by rw [uAlphaH_mul]

theorem uAlphaEnc_trivial {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k : K) : uAlphaEnc (H := H) k 1 k = 1 := by
  unfold uAlphaEnc
  have h1 : uAlphaH (H := H) (K := K) 1 = 1 := rfl
  rw [h1, mul_one, onePlusY_mul_onePlusYInv]

theorem uAlphaEnc_d0 {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k₁ : K) (h : H) (k₂ : K) (g : H) :
    (uAlphaEnc k₁ h k₂).alg.d0 g = if g = h then 1 else 0 := by
  rw [(uAlphaEnc k₁ h k₂).d0_eq]
  simp [uAlphaEnc, uAlpha_mul_def, uAlphaMul, onePlusY, uAlphaH, onePlusYInv, mul_assoc]

theorem uAlphaEnc_d1 {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k₁ : K) (h : H) (k₂ : K) (h₀ : H) (k : K) (h₁ : H) :
    (uAlphaEnc k₁ h k₂).alg.d1 (h₀, k, h₁) =
      (if h₀ = 1 ∧ k = k₁ ∧ h₁ = h then 1 else 0) +
      (if h₀ = h ∧ k = k₂ ∧ h₁ = 1 then 1 else 0) := by
  simp only [uAlphaEnc, uAlpha_mul_def, uAlphaMul, truncMul, truncAdd, truncOne,
    onePlusY, uAlphaH, onePlusYInv, embH, yGen, Pi.zero_apply, zero_add, add_zero,
    zero_mul, mul_zero, Finset.sum_const_zero]
  have hinner : ∀ x : H, (∑ x1 : H,
      (if x1 = 1 then (1 : ZMod 2) else 0) * (if x1⁻¹ * x = h then 1 else 0)) =
      if x = h then 1 else 0 := by
    intro x
    rw [sum_ite_left 1]
    simp
  have hinner2 : ∀ x : H, (∑ x1 : H,
      (if (h₀, k, x1) = (1, k₁, 1) then (1 : ZMod 2) else 0) *
        (if x1⁻¹ * x = h then 1 else 0)) =
      if h₀ = 1 ∧ k = k₁ ∧ x = h then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single (1 : H)]
    · by_cases h0k : h₀ = 1 ∧ k = k₁ <;> by_cases hxh : x = h <;>
        simp [Prod.mk.injEq, h0k, hxh]
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner, hinner2]
  have hfirst : (∑ x : H,
      (if x = h then (1 : ZMod 2) else 0) *
        (if (x⁻¹ * h₀, k, h₁) = (1, k₂, 1) then 1 else 0)) =
      if h₀ = h ∧ k = k₂ ∧ h₁ = 1 then 1 else 0 := by
    rw [sum_ite_left h]
    by_cases hk : k = k₂ <;> by_cases hh1 : h₁ = 1 <;> by_cases h0h : h₀ = h <;>
      simp_all [eq_comm, Prod.mk.injEq, inv_mul_eq_one_iff']
  have hsecond : (∑ x : H,
      (if h₀ = 1 ∧ k = k₁ ∧ x = h then (1 : ZMod 2) else 0) *
        (if x⁻¹ * h₁ = 1 then 1 else 0)) =
      if h₀ = 1 ∧ k = k₁ ∧ h₁ = h then 1 else 0 := by
    by_cases h0k : h₀ = 1 ∧ k = k₁
    · rw [show (∑ x : H,
          (if h₀ = 1 ∧ k = k₁ ∧ x = h then (1 : ZMod 2) else 0) *
            (if x⁻¹ * h₁ = 1 then 1 else 0)) =
          (∑ x : H, (if x = h then (1 : ZMod 2) else 0) *
            (if x⁻¹ * h₁ = 1 then 1 else 0)) by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [h0k]]
      rw [sum_ite_left h]
      by_cases h1h : h₁ = h <;> simp [eq_comm, h0k, h1h, inv_mul_eq_one_iff']
    · have hzero : (∑ x : H,
          (if h₀ = 1 ∧ k = k₁ ∧ x = h then (1 : ZMod 2) else 0) *
            (if x⁻¹ * h₁ = 1 then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0k' : ¬ (h₀ = 1 ∧ k = k₁ ∧ x = h) := fun h => h0k ⟨h.1, h.2.1⟩
        simp [h0k']
      rw [hzero]
      simp [eq_comm, h0k]
      intro h0e hk1e hh
      exact h0k ⟨h0e, hk1e.symm⟩
  rw [hfirst, hsecond, add_comm]

theorem uAlphaEnc_d2_diag {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k₁ k₂ k : K) :
    (uAlphaEnc (H := H) k₁ 1 k₂).alg.d2 (1, k, 1, k, 1) =
      (if k = k₁ ∧ k = k₂ then 1 else 0) + (if k = k₂ then 1 else 0) := by
  have hstep : uAlphaEnc (H := H) k₁ 1 k₂ = onePlusY k₁ * onePlusYInv k₂ := by
    unfold uAlphaEnc
    have h1 : uAlphaH (H := H) (K := K) 1 = 1 := rfl
    rw [h1, mul_one]
  rw [hstep]
  simp only [uAlpha_mul_def, uAlphaMul, truncMul, truncAdd, truncOne,
    onePlusY, onePlusYInv, yGen, Pi.zero_apply, zero_add, add_zero,
    zero_mul, mul_zero, Finset.sum_const_zero]
  by_cases hk : k = k₂
  · simp [hk, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_left, sum_ite_right,
      Prod.mk.injEq, mul_assoc, add_comm]
  · simp [hk, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_left, sum_ite_right,
      Prod.mk.injEq, mul_assoc, add_comm]

/-- Lemma 5.1(ii) Triviality characterization. -/
theorem uAlphaEnc_eq_one_iff {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    (k₁ : K) (h : H) (k₂ : K) :
    uAlphaEnc k₁ h k₂ = 1 ↔ h = 1 ∧ k₁ = k₂ := by
  constructor
  · intro heq
    have h0 := congrArg (fun x : UAlpha H K => x.alg.d0 h) heq
    rw [uAlphaEnc_d0] at h0
    simp only [↓reduceIte] at h0
    have hh : h = 1 := by
      by_contra hne
      change (1 : ZMod 2) = if h = 1 then 1 else 0 at h0
      rw [if_neg hne] at h0
      exact absurd h0 (by decide)
    subst hh
    have h1 := congrArg (fun x : UAlpha H K => x.alg.d1 (1, k₁, 1)) heq
    rw [uAlphaEnc_d1] at h1
    rw [show (1 : UAlpha H K) = uAlphaOne (H := H) (K := K) from rfl] at h1
    simp [uAlphaOne, truncOne] at h1
    have hk : k₁ = k₂ := by
      by_contra hne
      simp [hne] at h1
    exact ⟨rfl, hk⟩
  · rintro ⟨rfl, rfl⟩
    exact uAlphaEnc_trivial k₁

/-- Lemma 5.1(ii) Faithfulness: active triples are uniquely recovered in `U_α`. -/
theorem uAlphaEnc_injective {H K : Type} [Group H] [Fintype H] [DecidableEq H] [DecidableEq K]
    {k₁ k₂ k₁' k₂' : K} {h h' : H}
    (hact : ¬ (h = 1 ∧ k₁ = k₂))
    (heq : uAlphaEnc k₁ h k₂ = uAlphaEnc k₁' h' k₂') :
    k₁ = k₁' ∧ h = h' ∧ k₂ = k₂' := by
  have hh : h = h' := by
    have h0 := congrArg (fun x : UAlpha H K => x.alg.d0 h) heq
    rw [uAlphaEnc_d0, uAlphaEnc_d0] at h0
    simp only [↓reduceIte] at h0
    by_contra hne
    rw [if_neg hne] at h0
    exact absurd h0 (by decide)
  subst hh
  by_cases hh1 : h = 1
  · subst hh1
    have hk12 : k₁ ≠ k₂ := fun hk => hact ⟨rfl, hk⟩
    have hk2 : k₂ = k₂' := by
      have h2 := congrArg (fun x : UAlpha H K => x.alg.d2 (1, k₂, 1, k₂, 1)) heq
      rw [uAlphaEnc_d2_diag, uAlphaEnc_d2_diag] at h2
      have hne1 : ¬ (k₂ = k₁ ∧ k₂ = k₂) := fun ⟨h, _⟩ => hk12 h.symm
      rw [if_neg hne1, if_pos rfl, zero_add] at h2
      by_contra hne2
      have hne3 : ¬ (k₂ = k₁' ∧ k₂ = k₂') := fun ⟨_, h⟩ => hne2 h
      rw [if_neg hne3, if_neg hne2, add_zero] at h2
      exact absurd h2 (by decide)
    subst hk2
    have hk1 : k₁ = k₁' := by
      have h1 := congrArg (fun x : UAlpha H K => x.alg.d1 (1, k₁, 1)) heq
      rw [uAlphaEnc_d1, uAlphaEnc_d1] at h1
      simp only [true_and, and_true, ↓reduceIte, if_neg hk12, add_zero] at h1
      by_contra hne1
      rw [if_neg hne1] at h1
      exact absurd h1 (by decide)
    exact ⟨hk1, rfl, rfl⟩
  · have hk1 : k₁ = k₁' := by
      have h1 := congrArg (fun x : UAlpha H K => x.alg.d1 (1, k₁, h)) heq
      rw [uAlphaEnc_d1, uAlphaEnc_d1] at h1
      have hne : ¬ (1 = h ∧ k₁ = k₂ ∧ h = 1) := fun ⟨_, _, h1'⟩ => hh1 h1'
      have hne' : ¬ (1 = h ∧ k₁ = k₂' ∧ h = 1) := fun ⟨_, _, h1'⟩ => hh1 h1'
      rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg hne, if_neg hne', add_zero, add_zero] at h1
      by_contra hne1
      rw [if_neg (fun ⟨_, hk, _⟩ => hne1 hk)] at h1
      exact absurd h1 (by decide)
    have hk2 : k₂ = k₂' := by
      have h1 := congrArg (fun x : UAlpha H K => x.alg.d1 (h, k₂, 1)) heq
      rw [uAlphaEnc_d1, uAlphaEnc_d1] at h1
      have hne : ¬ (h = 1 ∧ k₂ = k₁ ∧ 1 = h) := fun ⟨h1', _, _⟩ => hh1 h1'
      have hne' : ¬ (h = 1 ∧ k₂ = k₁' ∧ 1 = h) := fun ⟨h1', _, _⟩ => hh1 h1'
      rw [if_neg hne, if_pos ⟨rfl, rfl, rfl⟩, if_neg hne', zero_add, zero_add] at h1
      by_contra hne2
      rw [if_neg (fun ⟨_, hk, _⟩ => hne2 hk)] at h1
      exact absurd h1 (by decide)
    exact ⟨hk1, rfl, hk2⟩

end DivisorCore
