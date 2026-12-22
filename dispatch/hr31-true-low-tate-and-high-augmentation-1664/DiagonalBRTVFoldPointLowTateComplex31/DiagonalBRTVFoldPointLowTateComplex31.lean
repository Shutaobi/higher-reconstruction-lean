import HigherReconstruction.DiagonalBRTVFoldPointHighTailComplex31

/-! The full, high and low cuts of the same reduced Fold row space.
The low cut has exterior cardinality at most -n in degree n, and is
the literal Tate quotient, not a new selected model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalMixed DiagonalWeights
open PointRecovery PointRecovery.Morita DiagonalRight DiagonalTower
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

def pointFullFoldMask31 (n : ℤ) : PointParityRows31 hb → Prop
  | Sum.inl _ => n ≤ 0 ∧ n%2=0
  | Sum.inr _ => n ≤ 0 ∧ n%2≠0

def pointLowTateMask31 (n : ℤ) : PointParityRows31 hb → Prop
  | Sum.inl i => n ≤ 0 ∧ n%2=0 ∧ len I i.val ≤ -n
  | Sum.inr i => n ≤ 0 ∧ n%2≠0 ∧ len I i.val ≤ -n

def pointFullFoldRow31 (n : ℤ) (x : PointParityRows31 hb → R) : Prop :=
  ∀ i, ¬ pointFullFoldMask31 hb n i → x i = 0

def pointLowTateTerm31 (n : ℤ) : Submodule R (PointParityRows31 hb → R) where
  carrier := {x | ∀ i, ¬ pointLowTateMask31 hb n i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i+y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a x hx i hi
    change a*x i=0
    rw [hx i hi, mul_zero]

def pointLowTateCut31 (n : ℤ) : (PointParityRows31 hb → R) →ₗ[R] (PointParityRows31 hb → R) := by
  classical
  exact {
    toFun := fun x i => if pointLowTateMask31 hb n i then x i else 0
    map_add' := by intro x y; funext i; by_cases hi : pointLowTateMask31 hb n i <;> simp [hi]
    map_smul' := by intro a x; funext i; by_cases hi : pointLowTateMask31 hb n i <;> simp [hi] }

omit [Algebra k R] in
theorem pointLowTateCut31_coord (n : ℤ) (x : PointParityRows31 hb → R) (i : PointParityRows31 hb) :
    pointLowTateCut31 hb n x i = by
      classical
      exact if pointLowTateMask31 hb n i then x i else 0 := by
  classical
  rfl

omit [Algebra k R] in
theorem pointLowTateCut31_mem (n : ℤ) (x : PointParityRows31 hb → R) :
    pointLowTateCut31 hb n x ∈ pointLowTateTerm31 (R:=R) hb n := by
  intro i hi
  rw [pointLowTateCut31_coord, if_neg hi]

omit [Algebra k R] in
theorem pointLowTateCut31_fixed (n : ℤ) (x : PointParityRows31 hb → R)
    (hx : x ∈ pointLowTateTerm31 (R:=R) hb n) : pointLowTateCut31 hb n x = x := by
  classical
  funext i
  rw [pointLowTateCut31_coord]
  by_cases hi : pointLowTateMask31 hb n i
  · rw [if_pos hi]
  · rw [if_neg hi, hx i hi]

omit [Algebra k R] in
theorem pointLowTateCut31_zero_pos (n : ℤ) (hn : 0<n) (x : PointParityRows31 hb → R) :
    pointLowTateCut31 hb n x = 0 := by
  classical
  funext i
  have hi : ¬ pointLowTateMask31 hb n i := by
    intro hp
    cases i <;> exact (not_le_of_gt hn) hp.1
  rw [pointLowTateCut31_coord, if_neg hi]
  rfl

omit [Algebra k R] in
theorem pointLowTateCut31_kills_high (n : ℤ) (x : PointParityRows31 hb → R)
    (hx : x ∈ pointHighTailTerm31 (R:=R) hb n) : pointLowTateCut31 hb n x = 0 := by
  classical
  funext i
  rw [pointLowTateCut31_coord]
  by_cases h : pointLowTateMask31 hb n i
  · rw [if_pos h]
    exact hx i (by
      intro hh
      cases i with
      | inl j =>
        have hlow : len I j.val ≤ -n := h.2.2
        have hhigh : 1-n ≤ len I j.val := hh.2.2
        omega
      | inr j =>
        have hlow : len I j.val ≤ -n := h.2.2
        have hhigh : 1-n ≤ len I j.val := hh.2.2
        omega)
  · rw [if_neg h]
    rfl

omit [Algebra k R] in
theorem pointLowTate_full_of_mem31 (n : ℤ) (x : PointParityRows31 hb → R)
    (hx : x ∈ pointLowTateTerm31 (R:=R) hb n) : pointFullFoldRow31 hb n x := by
  intro i hi
  exact hx i (by intro h; cases i <;> exact hi ⟨h.1,h.2.1⟩)

omit [Algebra k R] in
theorem pointLowTate_remainder_high31 (n : ℤ) (x : PointParityRows31 hb → R)
    (hx : pointFullFoldRow31 hb n x) :
    x - pointLowTateCut31 hb n x ∈ pointHighTailTerm31 (R:=R) hb n := by
  classical
  intro i hi
  change x i - pointLowTateCut31 hb n x i = 0
  rw [pointLowTateCut31_coord]
  by_cases hf : pointFullFoldMask31 hb n i
  · have hl : pointLowTateMask31 hb n i := by
      cases i <;> exact ⟨hf.1,hf.2,by
        by_contra! hcard
        exact hi ⟨hf.1,hf.2,by omega⟩⟩
    rw [if_pos hl, sub_self]
  · have hzero := hx i hf
    rw [hzero]
    split <;> rw [sub_zero]

theorem pointParityD31_full (n : ℤ) (hn : n+1 ≤ 0) (x : PointParityRows31 hb → R)
    (hx : pointFullFoldRow31 hb n x) : pointFullFoldRow31 hb (n+1) (pointParityD31 s hb x) := by
  intro i hi
  cases i with
  | inl i =>
    have hodd : (n+1)%2 ≠ 0 := fun h => hi ⟨hn,h⟩
    have heven : n%2=0 := by omega
    have hz : (fun j : Fold.Row (point hb) (-1) => x (Sum.inr j)) = 0 := by
      funext j
      exact hx (Sum.inr j) (fun h => h.2 heven)
    change foldReducedDOne31 s (point hb) (fun j => x (Sum.inr j)) i = 0
    rw [hz, map_zero, Pi.zero_apply]
  | inr i =>
    have heven : (n+1)%2=0 := by
      by_contra h
      exact hi ⟨hn,h⟩
    have hodd : n%2≠0 := by omega
    have hz : (fun j : Fold.Row (point hb) 0 => x (Sum.inl j)) = 0 := by
      funext j
      exact hx (Sum.inl j) (fun h => hodd h.2)
    change foldReducedDZero31 s (point hb) (fun j => x (Sum.inl j)) i = 0
    rw [hz, map_zero, Pi.zero_apply]

theorem pointLowTateCut31_comm (n : ℤ) (x : PointParityRows31 hb → R)
    (hx : pointFullFoldRow31 hb n x) :
    pointLowTateCut31 hb (n+1) (pointParityD31 s hb (pointLowTateCut31 hb n x)) =
      pointLowTateCut31 hb (n+1) (pointParityD31 s hb x) := by
  by_cases h : n+1≤0
  · let y : pointHighTailTerm31 (R:=R) hb n := ⟨x-pointLowTateCut31 hb n x,
      pointLowTate_remainder_high31 hb n x hx⟩
    have hd := (pointHighTailD31 s hb n y).property
    rw [pointHighTailD31, dif_pos h] at hd
    change pointParityD31 s hb (x-pointLowTateCut31 hb n x) ∈ pointHighTailTerm31 (R:=R) hb (n+1) at hd
    have hz := pointLowTateCut31_kills_high hb (n+1) _ hd
    rw [map_sub, map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  · rw [pointLowTateCut31_zero_pos hb (n+1) (by omega),
      pointLowTateCut31_zero_pos hb (n+1) (by omega)]

def pointLowTateD31 (n : ℤ) : pointLowTateTerm31 (R:=R) hb n →ₗ[R] pointLowTateTerm31 (R:=R) hb (n+1) :=
  (((pointLowTateCut31 hb (n+1)).comp (pointParityD31 s hb)).domRestrict _).codRestrict _
    (fun x => pointLowTateCut31_mem hb (n+1) (pointParityD31 s hb x.val))

def pointLowTateComplex31 : Cochain.{u,u} R where
  X n := pointLowTateTerm31 (R:=R) hb n
  d := pointLowTateD31 s hb
  dd := by
    intro n x
    apply Subtype.ext
    change pointLowTateCut31 hb (n+1+1) (pointParityD31 s hb
      (pointLowTateCut31 hb (n+1) (pointParityD31 s hb x.val))) = 0
    by_cases hn : n+1≤0
    · have hf := pointParityD31_full s hb n hn x.val (pointLowTate_full_of_mem31 hb n x.val x.property)
      rw [pointLowTateCut31_comm s hb (n+1) _ hf, pointParityD31_square s hb, map_zero]
    · rw [pointLowTateCut31_zero_pos hb (n+1) (by omega), map_zero, map_zero]

#print axioms pointLowTateCut31_mem
#print axioms pointLowTateCut31_fixed
#print axioms pointLowTateCut31_kills_high
#print axioms pointLowTate_remainder_high31
#print axioms pointParityD31_full
#print axioms pointLowTateCut31_comm
#print axioms pointLowTateComplex31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
