import D5ActualBundleStructureIsoAlongIso
import D5ActualBundleTransportStructureSplitAlongIso

/-! Transport the chosen original split O-summand along the exact
original scheme isomorphism. The structure identification used to
transport j and p is the preceding actual one, not new input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualTransportOriginalStructureSplit
    (ε : X ≅ Y) {T : Y.Modules}
    (j : nativeStructureModule Y ⟶ T) (p : T ⟶ nativeStructureModule Y)
    (e₀ : End T) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    ∃ (j' : nativeStructureModule X ⟶ (nativeActualBundleTransportAlongIso ε).obj T)
      (p' : (nativeActualBundleTransportAlongIso ε).obj T ⟶ nativeStructureModule X),
      j' ≫ p' = 𝟙 _ ∧ p' ≫ j' = (nativeActualBundleTransportAlongIso ε).map e₀ :=
  nativeActualBundleTransportAlongIso_structureSplit ε (nativeActualBundleStructureIsoAlongIso ε)
    j p e₀ split mark

#print axioms nativeActualTransportOriginalStructureSplit
end HigherReconstruction.D5ActualAffine
end
