import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneCokernelInjective31
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The first two differential arrows of the good shift of the same
quotient Hom cochain. At the bottom we divide by the actual image of
the original degree-zero differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

def actualFibreQuotientHomGoodShiftDZero31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    actualFibreQuotientHomDegreeOneCokernel31 s J →ₗ[R]
      (actualFibreQuotientHomCochain31 s J).X ((0+1)+1) := by
  let E := actualFibreQuotientHomCochain31 s J
  refine (LinearMap.range (E.d 0)).liftQ (E.d (0+1)) ?_
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  exact (show E.d 0 x ∈ LinearMap.ker (E.d (0+1)) ↔ E.d (0+1) (E.d 0 x) = 0
    from LinearMap.mem_ker).mpr (E.dd 0 x)

abbrev actualFibreQuotientHomGoodShiftDOne31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    (actualFibreQuotientHomCochain31 s J).X ((0+1)+1) →ₗ[R]
      (actualFibreQuotientHomCochain31 s J).X (((0+1)+1)+1) :=
  (actualFibreQuotientHomCochain31 s J).d ((0+1)+1)

theorem actualFibreQuotientHomGoodShiftDZero_mkQ31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (z : (actualFibreQuotientHomCochain31 s J).X (0+1)) :
    actualFibreQuotientHomGoodShiftDZero31 s J
        ((LinearMap.range ((actualFibreQuotientHomCochain31 s J).d 0)).mkQ z) =
      (actualFibreQuotientHomCochain31 s J).d (0+1) z := rfl

theorem actualFibreQuotientHomGoodShiftLow_sq31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (q : actualFibreQuotientHomDegreeOneCokernel31 s J) :
    actualFibreQuotientHomGoodShiftDOne31 s J (actualFibreQuotientHomGoodShiftDZero31 s J q) = 0 := by
  let E := actualFibreQuotientHomCochain31 s J
  obtain ⟨z, rfl⟩ := (LinearMap.range (E.d 0)).mkQ_surjective q
  exact E.dd (0+1) z

theorem actualFibreQuotientHomGoodShiftDZero_range31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    LinearMap.range (actualFibreQuotientHomGoodShiftDZero31 s J) =
      LinearMap.range ((actualFibreQuotientHomCochain31 s J).d (0+1)) := by
  let E := actualFibreQuotientHomCochain31 s J
  ext x
  change (∃ q, actualFibreQuotientHomGoodShiftDZero31 s J q = x) ↔ ∃ z, E.d (0+1) z = x
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := (LinearMap.range (E.d 0)).mkQ_surjective q
    exact ⟨z, (actualFibreQuotientHomGoodShiftDZero_mkQ31 s J z).symm.trans hq⟩
  · rintro ⟨z, hz⟩
    exact ⟨(LinearMap.range (E.d 0)).mkQ z,
      (actualFibreQuotientHomGoodShiftDZero_mkQ31 s J z).trans hz⟩

theorem actualFibreQuotientHomGoodShiftLow_exact_iff31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Function.Exact (actualFibreQuotientHomGoodShiftDZero31 s J)
      (actualFibreQuotientHomGoodShiftDOne31 s J) ↔
    Function.Exact ((actualFibreQuotientHomCochain31 s J).d (0+1))
      ((actualFibreQuotientHomCochain31 s J).d ((0+1)+1)) := by
  constructor
  · intro h
    exact LinearMap.exact_iff.mpr ((LinearMap.exact_iff.mp h).trans
      (actualFibreQuotientHomGoodShiftDZero_range31 s J))
  · intro h
    exact LinearMap.exact_iff.mpr ((LinearMap.exact_iff.mp h).trans
      (actualFibreQuotientHomGoodShiftDZero_range31 s J).symm)

#print axioms actualFibreQuotientHomGoodShiftDZero31
#print axioms actualFibreQuotientHomGoodShiftDZero_mkQ31
#print axioms actualFibreQuotientHomGoodShiftLow_sq31
#print axioms actualFibreQuotientHomGoodShiftDZero_range31
#print axioms actualFibreQuotientHomGoodShiftLow_exact_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
