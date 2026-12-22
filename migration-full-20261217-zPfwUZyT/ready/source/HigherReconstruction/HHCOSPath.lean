import HigherReconstruction.HHCOSInput

/-!
# Strict quasi-isomorphism paths between dg algebras with arbitrary grading

Cohomology transport is computed in every degree, with inverse maps
on the backward arrows. Intermediate objects do not carry minimal
models or a common presentation of their degree-zero algebra.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


abbrev H (D : AlgebraDG k) (i : ℤ) := At.H D.W D.d i

def side (P : DGSide U Q) : AlgebraDG k :=
  { T := Q, W := P.weight, d := P.dQ, valid := laws P }

def truncated (P : DGSide U Q) (c : ℤ) : AlgebraDG k where
  T := P.Trunc c
  W := P.truncW c
  d := P.truncD c
  valid := {
    grading := P.trunc_internal c
    unit := by simpa only [map_one] using P.trunc_mem c P.one_weight
    product := fun x y => P.trunc_mul_grade c x y
    shift := fun x => P.trunc_grade c x
    square := P.truncD_sq c
    leibniz := fun x => P.trunc_leibniz c x }

structure Edge (X Y : AlgebraDG k) where
  f : StrictDG X.W X.d Y.W Y.d
  qi : f.QuasiIso

inductive Zigzag : AlgebraDG k → AlgebraDG k → Type (u+1) where
  | nil (X : AlgebraDG k) : Zigzag X X
  | fwd {X Y Z} (p : Zigzag X Y) (f : Edge Y Z) : Zigzag X Z
  | bwd {X Y Z} (p : Zigzag X Y) (f : Edge Z Y) : Zigzag X Z

variable {X Y Z : AlgebraDG k}

def Edge.equiv (f : Edge X Y) (i : ℤ) : H X i ≃ₗ[k] H Y i :=
  LinearEquiv.ofBijective (f.f.onH i) (f.qi i)

theorem Edge.equiv_apply (f : Edge X Y) (i : ℤ) (x : H X i) :
    f.equiv i x = f.f.onH i x := rfl

def Zigzag.equiv : {X Y : AlgebraDG k} → Zigzag X Y → (i : ℤ) → H X i ≃ₗ[k] H Y i
  | _, _, .nil _, _ => LinearEquiv.refl k _
  | _, _, .fwd q a, i => (q.equiv i).trans (a.equiv i)
  | _, _, .bwd q a, i => (q.equiv i).trans (a.equiv i).symm

theorem Zigzag.equiv_nil (X : AlgebraDG k) (i : ℤ) :
    (Zigzag.nil X).equiv i = LinearEquiv.refl k _ := by rw [equiv]

theorem Zigzag.equiv_fwd (p : Zigzag X Y) (f : Edge Y Z) (i : ℤ) :
    (p.fwd f).equiv i = (p.equiv i).trans (f.equiv i) := by rw [equiv]

theorem Zigzag.equiv_bwd (p : Zigzag X Y) (f : Edge Z Y) (i : ℤ) :
    (p.bwd f).equiv i = (p.equiv i).trans (f.equiv i).symm := by rw [equiv]

end HigherReconstruction.HHPrimitive.COS
