import D5ActualCechPullbackSameOpenFace
import D5ActualCechNonemptySignedBase

/-! The signed differential on actual ordered End(T) sections
commutes with tensor and with the actual lifted cover. The target
restrictions are those on the same inverse atlas, not inferred from
the sign calculation. All comparisons are used only on nonempty
finite intersections. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem betaBaseLinear_actual_delta
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T') (n : ℕ) :
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' s) := fun s =>
      nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
        (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    let r := (P.nonemptyRestrictions aX).asStrict.edges
    let r' := (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges
    (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) (n+1)).toLinearMap.comp ((delta r n).lTensor A) =
      (delta r' n).comp (actualNonemptyBaseSlotsEquiv A (C.betaBaseLinear P) n).toLinearMap := by
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
      (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
  let E := P.nonemptyRestrictions aX
  let F := Q.nonemptyRestrictions (aY.comp (algebraMap B A))
  refine actualNonemptyCech_delta_base A (C.betaBaseLinear P) E.asStrict.edges F.asStrict.edges ?_ n
  intro t i hs a f
  let h := Finset.erase_subset i.val t
  have e : E.asStrict.edges t i = E.restrict hs h := E.asStrict_restrict_of_nonempty hs h
  have e' : F.asStrict.edges t i = F.restrict hs h := F.asStrict_restrict_of_nonempty hs h
  rw [e, e']
  exact C.betaAlg_face_tmul P Q hs h a f

#print axioms betaBaseLinear_actual_delta
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
