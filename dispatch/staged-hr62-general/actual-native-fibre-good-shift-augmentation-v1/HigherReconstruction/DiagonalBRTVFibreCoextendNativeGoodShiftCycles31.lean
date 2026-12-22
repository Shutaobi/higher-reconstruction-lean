import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftLowMaps31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneClassRead31

/-! The original degree-one cycles map to the actual good bottom
cycles by the same quotient projection. Its kernel is the frozen
degree-one exact submodule. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

abbrev actualFibreQuotientHomGoodShiftZeroCycles31 (s : Fibre k R F) (J : Cochain.{u,u} S) :=
  LinearMap.ker (actualFibreQuotientHomGoodShiftDZero31 s J)

def actualFibreQuotientHomOneCyclesToGoodZero31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1) →ₗ[R]
      actualFibreQuotientHomGoodShiftZeroCycles31 s J := by
  let E := actualFibreQuotientHomCochain31 s J
  let q := (LinearMap.range (E.d 0)).mkQ
  let Z := DiagonalClasses.cycles E (0+1)
  refine (q.comp Z.subtype).codRestrict (actualFibreQuotientHomGoodShiftZeroCycles31 s J) ?_
  intro z
  change actualFibreQuotientHomGoodShiftDZero31 s J (q z.val) = 0
  exact (actualFibreQuotientHomGoodShiftDZero_mkQ31 s J z.val).trans z.property

theorem actualFibreQuotientHomOneCyclesToGoodZero_val31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    (actualFibreQuotientHomOneCyclesToGoodZero31 s J z).val =
      (LinearMap.range ((actualFibreQuotientHomCochain31 s J).d 0)).mkQ z.val := rfl

theorem actualFibreQuotientHomOneCyclesToGoodZero_ker31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    LinearMap.ker (actualFibreQuotientHomOneCyclesToGoodZero31 s J) =
      DiagonalClasses.exacts (actualFibreQuotientHomCochain31 s J) (0+1) := by
  let E := actualFibreQuotientHomCochain31 s J
  let q := (LinearMap.range (E.d 0)).mkQ
  ext z
  change actualFibreQuotientHomOneCyclesToGoodZero31 s J z = 0 ↔
    z.val ∈ DiagonalEnriched.boundaries E (0+1)
  constructor
  · intro h
    have hz : q z.val = 0 :=
      congrArg (fun t : actualFibreQuotientHomGoodShiftZeroCycles31 s J => t.val) h
    have hb : actualFibreCoextendDegreeOneBoundary31 s J z.val :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    exact (actualFibreCoextendDegreeOneBoundary_iff_native31 s J z.val).mp hb
  · intro h
    have hb := (actualFibreCoextendDegreeOneBoundary_iff_native31 s J z.val).mpr h
    apply Subtype.ext
    change q z.val = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr hb

theorem actualFibreQuotientHomOneCyclesToGoodZero_surjective31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Function.Surjective (actualFibreQuotientHomOneCyclesToGoodZero31 s J) := by
  intro x
  let E := actualFibreQuotientHomCochain31 s J
  obtain ⟨z, hz⟩ := (LinearMap.range (E.d 0)).mkQ_surjective x.val
  have hzC : E.d (0+1) z = 0 :=
    (actualFibreQuotientHomGoodShiftDZero_mkQ31 s J z).symm.trans
      ((congrArg (actualFibreQuotientHomGoodShiftDZero31 s J) hz).trans x.property)
  refine ⟨⟨z, hzC⟩, ?_⟩
  exact Subtype.ext hz

#print axioms actualFibreQuotientHomOneCyclesToGoodZero31
#print axioms actualFibreQuotientHomOneCyclesToGoodZero_val31
#print axioms actualFibreQuotientHomOneCyclesToGoodZero_ker31
#print axioms actualFibreQuotientHomOneCyclesToGoodZero_surjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
