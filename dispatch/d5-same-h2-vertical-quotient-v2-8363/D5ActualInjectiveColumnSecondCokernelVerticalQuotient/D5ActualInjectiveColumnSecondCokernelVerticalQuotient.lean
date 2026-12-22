import D5ActualInjectiveColumnSecondCokernelTail
import D5ActualOriginalOldSameUEndDegreeTwoSectionProjection

/-! The actual right section quotient maps to the ordinary vertical
degree-two quotient of the same injective column. The raw old
negative-class read is taken at -w, so [w] maps to [Γm₂(w)].
In particular the input [-z] gives [-Γm₂(z)], the alpha representative
in the original signed degree-two calculation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {E : X.Modules}

namespace NativeActualModuleInjectiveCokernelColumn
variable (P : @NativeActualModuleInjectiveCokernelColumn X E)
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : X.Opens)
local notation "Q₂" => NativeActualModuleCokernelColumnTwoSections P V

abbrev SecondCokernelVerticalCoh : Type u :=
  let S := P.secondCokernelTail next
  NativeActualModuleSectionsVerticalCohOne (op V) S.d₀ S.d₁ S.d₀_comp_d₁_zero

theorem secondCokernelVerticalQuotientMap_respects
    (w w' : Q₂)
    (h : nativeActualSecondCokernelSectionClass P V w =
      nativeActualSecondCokernelSectionClass P V w') :
    (P.secondCokernelTail next).firstCokernelVerticalNegativeClass (op V) (-w) =
      (P.secondCokernelTail next).firstCokernelVerticalNegativeClass (op V) (-w') := by
  have hn : nativeActualSecondCokernelSectionClass P V (-(-w)) =
      nativeActualSecondCokernelSectionClass P V (-(-w')) := by
    simpa only [neg_neg] using h
  exact (P.secondCokernelTail_verticalNegativeClass_eq_iff next (op V) (-w) (-w')).mpr
    ((nativeActualSecondCokernelSectionClass_neg_eq_iff P V (-w) (-w')).mp hn)

def secondCokernelVerticalQuotientMap :
    NativeActualSecondCokernelSectionQuotient P V → P.SecondCokernelVerticalCoh next V :=
  Quotient.lift
    (fun w => (P.secondCokernelTail next).firstCokernelVerticalNegativeClass (op V) (-w))
    (fun w w' h => P.secondCokernelVerticalQuotientMap_respects next V w w' (Quotient.sound h))

theorem secondCokernelVerticalQuotientMap_mk (w : Q₂) :
    P.secondCokernelVerticalQuotientMap next V (nativeActualSecondCokernelSectionClass P V w) =
      (P.secondCokernelTail next).firstCokernelVerticalNegativeClass (op V) (-w) := rfl

theorem secondCokernelVerticalQuotientMap_mk_neg (z : Q₂) :
    P.secondCokernelVerticalQuotientMap next V (nativeActualSecondCokernelSectionClass P V (-z)) =
      (P.secondCokernelTail next).firstCokernelVerticalNegativeClass (op V) z :=
  (P.secondCokernelVerticalQuotientMap_mk next V (-z)).trans
    (congrArg (fun t : Q₂ => (P.secondCokernelTail next).firstCokernelVerticalNegativeClass (op V) t) (neg_neg z))

#print axioms secondCokernelVerticalQuotientMap_respects
#print axioms secondCokernelVerticalQuotientMap
#print axioms secondCokernelVerticalQuotientMap_mk_neg
end NativeActualModuleInjectiveCokernelColumn
end HigherReconstruction.D5ActualAffine
end
