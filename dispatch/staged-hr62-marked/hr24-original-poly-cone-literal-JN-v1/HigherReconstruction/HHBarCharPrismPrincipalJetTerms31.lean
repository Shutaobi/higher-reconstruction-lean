import HigherReconstruction.DiagonalTowerComplex
import Mathlib.Algebra.Module.Torsion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual quotient of the terms by a principal scalar. Its
submodule is the literal ideal action, which is the image of multiplication
by the chosen scalar, not a model with a supplied kernel. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
open scoped Pointwise
universe u v

variable {R : Type u} [CommRing R]

abbrev principalScalarIdeal31 (r : R) : Ideal R := Ideal.span ({r} : Set R)

variable (C : Cochain.{u,v} R) (r : R)

abbrev principalScalarSub31 (n : ℤ) : Submodule R (C.X n) :=
  principalScalarIdeal31 r • (⊤ : Submodule R (C.X n))

abbrev principalScalarTerm31 (n : ℤ) := C.X n ⧸ principalScalarSub31 C r n

theorem principalScalarSub_mem31 (n : ℤ) (x : C.X n) :
    x ∈ principalScalarSub31 C r n ↔ ∃ y : C.X n, r • y = x := by
  constructor
  · have hle : principalScalarSub31 C r n ≤
        LinearMap.range (r • (LinearMap.id : C.X n →ₗ[R] C.X n)) := by
      apply Submodule.smul_le.mpr
      intro a ha v _
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine ⟨s • v, ?_⟩
      exact (mul_smul r s v).symm
    exact fun hx => hle hx
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton r)) Submodule.mem_top

def principalScalarReduction31 (n : ℤ) :
    C.X n →ₛₗ[Ideal.Quotient.mk (principalScalarIdeal31 r)] principalScalarTerm31 C r n where
  toFun := (principalScalarSub31 C r n).mkQ
  map_add' := (principalScalarSub31 C r n).mkQ.map_add
  map_smul' a x := (Module.Quotient.mk_smul_mk
    (M := C.X n) (I := principalScalarIdeal31 r) a x).symm

def principalScalarBaseD31 (n : ℤ) :
    principalScalarTerm31 C r n →ₗ[R] principalScalarTerm31 C r (n + 1) :=
  (principalScalarSub31 C r n).liftQ ((principalScalarSub31 C r (n + 1)).mkQ.comp (C.d n))
    (by
      intro x hx
      obtain ⟨a, ha⟩ := (principalScalarSub_mem31 C r n x).mp hx
      apply LinearMap.mem_ker.mpr
      change (principalScalarSub31 C r (n + 1)).mkQ (C.d n x) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (principalScalarSub_mem31 C r (n + 1) (C.d n x)).mpr
        ⟨C.d n a, (map_smul (C.d n) r a).symm.trans (congrArg (C.d n) ha)⟩)

#print axioms principalScalarSub_mem31
#print axioms principalScalarReduction31
#print axioms principalScalarBaseD31
end HigherReconstruction.DiagonalTower
