import D5ActualGlobalStructureEndScalar

/-! The genuine Γ(O) ring isomorphism is over the chosen base scalar
map. This is the same multiplication-on-sections map, not an arbitrary
equivalence between isomorphic copies. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {B : Type u} [CommRing B]

def nativeActualGlobalStructureEndBaseAlgEquiv
    (X : Scheme.{u}) (a : B →+* chartRing (⊤ : X.Opens)) :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B R := a.toAlgebra
    letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
    R ≃ₐ[B] End (nativeStructureModule X) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra B R := a.toAlgebra
  letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
  exact { nativeActualGlobalStructureEndRingEquiv X with commutes' := fun _ => rfl }

theorem nativeActualGlobalStructureEndBaseAlgEquiv_reads
    (X : Scheme.{u}) (a : B →+* chartRing (⊤ : X.Opens)) (r : chartRing (⊤ : X.Opens)) :
    nativeActualGlobalStructureEndBaseAlgEquiv X a r =
      nativeActualGlobalEnd_scalar (nativeStructureModule X) r := rfl

#print axioms nativeActualGlobalStructureEndBaseAlgEquiv
#print axioms nativeActualGlobalStructureEndBaseAlgEquiv_reads
end HigherReconstruction.D5ActualAffine
end
