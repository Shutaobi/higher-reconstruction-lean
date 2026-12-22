import HigherReconstruction.DiagonalBRTVFoldPointReducedHigh31

/-! The true high-coordinate subcomplex terms of the reduced Fold.
They are finite free on their actual high rows and vanish when the
threshold exceeds the rank of the original exterior generator space. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalMixed
open ExteriorFiniteBasis DiagonalWeights PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (hb : Splits F b)

abbrev FoldPointHighRows31 (n q : ℤ) := {i : Fold.Row (point hb) n // q ≤ len I i.val}

def foldPointHighSubmodule31 (n q : ℤ) : Submodule R (Fold.Row (point hb) n → R) where
  carrier := {x | foldPointReducedHigh31 hb n q x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a x hx i hi
    change a * x i = 0
    rw [hx i hi, mul_zero]

def foldPointHighRowsEquiv31 (n q : ℤ) :
    (foldPointHighSubmodule31 (R:=R) hb n q : Type u) ≃ₗ[R] (FoldPointHighRows31 hb n q → R) where
  toFun x i := x.val i.val
  invFun z := ⟨(fun i => if h : q ≤ len I i.val then z ⟨i,h⟩ else 0), by
    intro i hi
    exact dif_neg (not_le_of_gt hi)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if h : q ≤ len I i.val then x.val i else 0) = x.val i
    by_cases hi : q ≤ len I i.val
    · rw [dif_pos hi]
    · rw [dif_neg hi, x.property i (lt_of_not_ge hi)]
  right_inv z := by
    funext i
    change (if h : q ≤ len I i.val.val then z ⟨i.val,h⟩ else 0) = z i
    rw [dif_pos i.property]
  map_add' x y := rfl
  map_smul' a x := rfl

def foldPointHighBasis31 (n q : ℤ) :
    Module.Basis (FoldPointHighRows31 hb n q) R (foldPointHighSubmodule31 (R:=R) hb n q) := by
  classical
  exact (Pi.basisFun R _).map (foldPointHighRowsEquiv31 (R:=R) hb n q).symm

omit [Algebra k R] in
theorem foldPointHighProjective31 (n q : ℤ) :
    Module.Projective R (foldPointHighSubmodule31 (R:=R) hb n q) := by
  letI : Module.Free R (foldPointHighSubmodule31 (R:=R) hb n q) :=
    Module.Free.of_basis (foldPointHighBasis31 (R:=R) hb n q)
  infer_instance

omit [Algebra k R] in
theorem foldPointHighFinite31 (n q : ℤ) :
    Module.Finite R (foldPointHighSubmodule31 (R:=R) hb n q) :=
  Module.Finite.of_basis (foldPointHighBasis31 (R:=R) hb n q)

private theorem weight_le_rank31 (n : ℕ) (i : Idx n) : weight n i ≤ n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    change Idx n ⊕ Idx n at i
    rcases i with i | i
    · change weight n i ≤ (n+1:ℕ)
      have h := ih i
      omega
    · change weight n i + 1 ≤ (n+1:ℕ)
      have h := ih i
      omega

omit [Algebra k R] in
theorem foldPointHighSubmodule31_vanish (n q : ℤ) (h : (Fintype.card I : ℤ) < q) :
    Subsingleton (foldPointHighSubmodule31 (R:=R) hb n q : Type u) := by
  refine ⟨fun x y => Subtype.ext (funext fun i => ?_)⟩
  have hi : len I i.val < q := lt_of_le_of_lt (weight_le_rank31 (Fintype.card I) i.val) h
  exact (x.property i hi).trans (y.property i hi).symm

variable (s : Fibre k R F)

def foldPointHighDOne31 (q : ℤ) :
    foldPointHighSubmodule31 (R:=R) hb (-1) q →ₗ[R] foldPointHighSubmodule31 (R:=R) hb 0 (q-1) :=
  ((foldReducedDOne31 s (point hb)).domRestrict _).codRestrict _
    (fun x => foldPointReducedHigh31_d₁ s hb q x.val x.property)

def foldPointHighDZero31 (q : ℤ) :
    foldPointHighSubmodule31 (R:=R) hb 0 q →ₗ[R] foldPointHighSubmodule31 (R:=R) hb (-1) (q-1) :=
  ((foldReducedDZero31 s (point hb)).domRestrict _).codRestrict _
    (fun x => foldPointReducedHigh31_d₀ s hb q x.val x.property)

theorem foldPointHighDOneDZero31 (q : ℤ) (x : foldPointHighSubmodule31 (R:=R) hb 0 q) :
    foldPointHighDOne31 hb s (q-1) (foldPointHighDZero31 hb s q x) = 0 :=
  Subtype.ext (foldReducedDOneDZero31 s (point hb) x.val)

theorem foldPointHighDZeroDOne31 (q : ℤ) (x : foldPointHighSubmodule31 (R:=R) hb (-1) q) :
    foldPointHighDZero31 hb s (q-1) (foldPointHighDOne31 hb s q x) = 0 :=
  Subtype.ext (foldReducedDZeroDOne31 s (point hb) x.val)

#print axioms foldPointHighRowsEquiv31
#print axioms foldPointHighProjective31
#print axioms foldPointHighFinite31
#print axioms foldPointHighSubmodule31_vanish
#print axioms foldPointHighDOneDZero31
#print axioms foldPointHighDZeroDOne31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
