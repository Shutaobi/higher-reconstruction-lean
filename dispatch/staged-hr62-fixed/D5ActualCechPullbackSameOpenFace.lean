import D5ActualCechPullbackSameOpenFixture
import D5ActualOuterEndPullbackFaceTensor

/-! A coordinate comparison for each nonempty ordered intersection
respects the actual inverse-atlas restriction maps, on every pure
tensor. Equality of opens transports the actual target maps. Only
the literal natural unit on the same module sheaf is used. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem betaAlg_face_tmul
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t)
    (a : A) (f : NativeActualCechEndSlot U T s) :
    letI : Algebra B (NativeActualCechEndSlot U T s) :=
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : Algebra B (NativeActualCechEndSlot U T t) :=
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U t) T
    C.betaAlg P t (hs.mono h) (a ⊗ₜ[B] (P.face hs h).map f) =
      (Q.face hs h).map (C.betaAlg P s hs (a ⊗ₜ[B] f)) := by
  let W := nativeAtlasFiniteIntersection U s
  let V := nativeAtlasFiniteIntersection U t
  let W' := nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s
  let V' := nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) t
  let eW : g ⁻¹ᵁ W = W' := nativeAtlasFiniteIntersection_preimage g U s
  let eV : g ⁻¹ᵁ V = V' := nativeAtlasFiniteIntersection_preimage g U t
  let h₀ : V ≤ W := nativeAtlasFiniteIntersection_subset U h
  let h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ W := fun _ hx => h₀ hx
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra aX W T
  letI : Algebra B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra aX V T
  let ht : t.Nonempty := hs.mono h
  let PW := C.pullSection s hs
  let PV := C.pullSection t ht
  let CW := C.pullRing s hs
  let CV := C.pullRing t ht
  let q := nativeActualEndFaceCongr T' h' eW.symm eV.symm (Q.face hs h)
  let y := PW.actualOuterEndPullbackAlg CW (P.fin s hs) (P.proj s hs) (a ⊗ₜ[B] f)
  let z := PV.actualOuterEndPullbackAlg CV (P.fin t ht) (P.proj t ht) (a ⊗ₜ[B] (P.face hs h).map f)
  have sectionSquare := nativeActualPullbackSections_square_two_opens g T T' W V h₀ h' PW PV
    C.unitNat (C.reads s hs) (C.reads t ht)
  have actual : q.map y = z :=
    nativeActualOuterEndPullback_face_tmul g T T' W V h₀ h' (P.denominators hs h)
      (nativeActualOpenDenominatorCongr eW.symm (Q.denominators hs h)) (P.ringLoc hs h) (P.modLoc hs h)
      (P.face hs h) q PW PV CW CV (P.fin s hs) (P.proj s hs) (P.fin t ht) (P.proj t ht) sectionSquare a f
  let jW := nativeActualEndOpenAlgebraCongr aY T' eW
  let jV := nativeActualEndOpenAlgebraCongr aY T' eV
  have transfer := nativeActualEndFaceCongr_map aY T' h' eW.symm eV.symm (Q.face hs h) (jW y)
  change q.map (nativeActualEndOpenAlgebraCongr aY T' eW.symm (jW y)) =
    nativeActualEndOpenAlgebraCongr aY T' eV.symm ((Q.face hs h).map (jW y)) at transfer
  have readW := nativeActualEndOpenAlgebraCongr_roundtrip aY T' eW y
  change nativeActualEndOpenAlgebraCongr aY T' eW.symm (jW y) = y at readW
  rw [readW] at transfer
  change jV z = (Q.face hs h).map (jW y)
  calc
    _ = jV (q.map y) := congrArg jV actual.symm
    _ = jV (nativeActualEndOpenAlgebraCongr aY T' eV.symm ((Q.face hs h).map (jW y))) := congrArg jV transfer
    _ = _ := nativeActualEndOpenAlgebraCongr_roundtrip aY T' eV.symm _

#print axioms betaAlg_face_tmul
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
