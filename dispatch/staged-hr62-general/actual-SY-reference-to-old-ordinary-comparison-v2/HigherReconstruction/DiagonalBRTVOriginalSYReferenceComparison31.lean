import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31

/-! The exact mathematical task for comparing the concrete canonical
singularity presentation to the already selected S is a naturality
comparison with its existing ordinary coherent projection. This supplies
all chart fibres at once, without choosing an alpha inverse in S. The
comparison itself is not inferred from objectwise matching. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

structure OriginalSYReferenceOrdinaryComparison31 (S : Singularity k R) where
  toOld : OriginalTableHZero31 (actualSYReferenceModel31 k (R:=R)) ⥤ OriginalTableHZero31 S.model
  ordinary : (OriginalCohCat31.projectionFunctor31 (actualSYReferenceSingularity31 k)) ⋙ toOld ≅
    OriginalCohCat31.projectionFunctor31 S

namespace OriginalSYReferenceOrdinaryComparison31
variable {S : Singularity k R} (X : OriginalSYReferenceOrdinaryComparison31 S)

def boundedRealization31 : OriginalNativeBoundedRealization31 S where
  fromBounded := actualSYReferenceFromBounded31 k ⋙ X.toOld
  quasi := by
    intro A B f hf
    letI : IsIso ((actualSYReferenceFromBounded31 k).map f) :=
      actualSYReferenceFromBounded_quasi31 k f hf
    exact inferInstanceAs (IsIso (X.toOld.map ((actualSYReferenceFromBounded31 k).map f)))
  perfectCone := by
    intro A B f hf
    letI : IsIso ((actualSYReferenceFromBounded31 k).map f) :=
      actualSYReferenceFromBounded_perfect31 k f hf
    exact inferInstanceAs (IsIso (X.toOld.map ((actualSYReferenceFromBounded31 k).map f)))
  ordinary := by
    let e : OriginalCohCat31.stalkFunctor31 R ⋙ (actualSYReferenceFromBounded31 k ⋙ X.toOld) =
        OriginalCohCat31.projectionFunctor31 (actualSYReferenceSingularity31 k) ⋙ X.toOld := by
      rw [← Functor.assoc, actualSYReferenceFromBounded_ordinary31]
    exact (eqToIso e) ≪≫ X.ordinary

theorem koszul_all_presentations31 [IsLocalRing R] {I : Type u} [Fintype I] {w : P k I}
    (cmp : OriginalSYReferenceOrdinaryComparison31 S) (s : Fibre k R w) : Koszul s S :=
  originalKoszul_of_bounded_quotientRealization31 s S
    (OriginalSYReferenceOrdinaryComparison31.boundedRealization31 cmp)

#print axioms OriginalSYReferenceOrdinaryComparison31
#print axioms boundedRealization31
#print axioms koszul_all_presentations31
end OriginalSYReferenceOrdinaryComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
