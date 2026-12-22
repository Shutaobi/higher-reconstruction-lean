import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedNative31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralDgReadback31
import Mathlib.CategoryTheory.Localization.Equivalence

/-! Consume only the precise ordinary localization clause of a given dg quotient realization of the first Drinfeld quotient. Its source is the same actual Cohs table, its H⁰ denominators are the actual strict quasi classes, and comparison is marked on this same H⁰ projection. Providing that dg quotient realization and its named localization theorem is not supplied here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable {S : Type (u+1)} {M : Table.{u,u,u+1} k S}
variable (J : Table.CohsStrictDgReadback31 (actualKoszulFiniteProjectiveCohsTable31 F) M)

abbrev actualKoszulCohsFirstDrinfeldProjectionHZero31 :=
  Table.closedHZeroReadbackFunctor31 J.toClosedHZeroReadback31

def actualKoszulCohsFirstDrinfeldOfOrdinary31
    (h : (actualKoszulCohsFirstDrinfeldProjectionHZero31 J).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    ActualKoszulCohsHZeroDerived31 F ≌ Table.OriginalHZeroObj31 M := by
  let J₀ := actualKoszulCohsFirstDrinfeldProjectionHZero31 J
  let W := actualKoszulCohsHZeroQuasi31 F
  letI : J₀.IsLocalization W := h
  let B := Localization.Construction.lift J₀ (Localization.inverts J₀ W)
  letI : B.IsEquivalence := inferInstanceAs
    ((Localization.Construction.lift J₀ (Localization.inverts J₀ W)).IsEquivalence)
  exact B.asEquivalence

omit [Fintype I] in
theorem actualKoszulCohsFirstDrinfeldOfOrdinary_fac31
    (h : (actualKoszulCohsFirstDrinfeldProjectionHZero31 J).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    actualKoszulCohsHZeroQ31 F ⋙ (actualKoszulCohsFirstDrinfeldOfOrdinary31 J h).functor =
      actualKoszulCohsFirstDrinfeldProjectionHZero31 J := by
  letI := h
  exact Localization.Construction.fac _ _

def actualKoszulCohsFirstDrinfeldNativeEquiv31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldProjectionHZero31 J).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    Table.OriginalHZeroObj31 M ≌ derived31 F :=
  (actualKoszulCohsFirstDrinfeldOfOrdinary31 J h).symm.trans (actualKoszulCohsHZeroDerivedNativeEquiv31 a)

#print axioms actualKoszulCohsFirstDrinfeldOfOrdinary31
#print axioms actualKoszulCohsFirstDrinfeldOfOrdinary_fac31
#print axioms actualKoszulCohsFirstDrinfeldNativeEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
