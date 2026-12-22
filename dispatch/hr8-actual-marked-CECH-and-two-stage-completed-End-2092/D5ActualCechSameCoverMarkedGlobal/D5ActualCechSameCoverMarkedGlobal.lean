import D5ActualCechSameCoverHZeroWithRead
import D5ActualChartOuterBaseEndGlobalScalar
import D5ActualChartOuterBaseEndMarked

/-! The actual global H⁰ comparison carries both the genuine
Γ(O) scalar action of the same map of schemes and the original
e₀ projector of the same T. The j/p hypothesis is checked on
the actual singleton opens and does not supply a new splitting. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {C : NativeActualCechPullbackData g U T T' aX aY} {P : NativeActualCechLocalizedFaces U T}

theorem ringIso_reads_global_structure_scalar
    (H : NativeActualGlobalHZeroWithRead C P)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t))
    (r : chartRing (⊤ : X.Opens)) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H.ringIso ((1 : A) ⊗ₜ[B] nativeActualGlobalEnd_scalar T r) =
      nativeActualGlobalEnd_scalar T' (g.appTop.hom r) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  apply H.ringIso_one_tmul_of_actual_slot_read Q cover overlap
  intro s
  let hs := orderedCechIntersection_nonempty s
  let W := nativeActualCechZeroOpen U s
  let e := nativeAtlasFiniteIntersection_preimage g U s.val
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra aX W T
  change nativeActualEndOpenAlgebraCongr aY T' e
    ((C.pullSection s.val hs).actualOuterEndPullbackAlg (C.pullRing s.val hs) (P.fin s.val hs) (P.proj s.val hs)
      ((1 : A) ⊗ₜ[B] evalLinear W T (nativeActualGlobalEnd_scalar T r))) = _
  rw [(C.pullSection s.val hs).actualOuterEndPullbackAlg_on_global_scalar
    (C.pullRing s.val hs) (P.fin s.val hs) (P.proj s.val hs) r]
  exact nativeActualEndOpenAlgebraCongr_eval aY T' e _

theorem ringIso_reads_global_marked_projector
    (H : NativeActualGlobalHZeroWithRead C P)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (j' : nativeStructureModule Y ⟶ T') (p' : T' ⟶ nativeStructureModule Y) (e₀' : T' ⟶ T')
    (mark : p ≫ j = e₀) (mark' : p' ≫ j' = e₀')
    (readJ : ∀ (s : Intersection m 0) (r : chartRing (nativeActualCechZeroOpen U s)),
      let W := nativeActualCechZeroOpen U s
      let PU := C.pullSection s.val (orderedCechIntersection_nonempty s)
      j'.val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) = PU.sections (j.val.app (op W) r))
    (readP : ∀ (s : Intersection m 0) (x : chartSections (nativeActualCechZeroOpen U s) T),
      let W := nativeActualCechZeroOpen U s
      let PU := C.pullSection s.val (orderedCechIntersection_nonempty s)
      p'.val.app (op (g ⁻¹ᵁ W)) (PU.sections x) = (g.app W).hom (p.val.app (op W) x)) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H.ringIso ((1 : A) ⊗ₜ[B] e₀) = e₀' := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  apply H.ringIso_one_tmul_of_actual_slot_read Q cover overlap
  intro s
  let hs := orderedCechIntersection_nonempty s
  let W := nativeActualCechZeroOpen U s
  let e := nativeAtlasFiniteIntersection_preimage g U s.val
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra aX W T
  change nativeActualEndOpenAlgebraCongr aY T' e
    ((C.pullSection s.val hs).actualOuterEndPullbackAlg (C.pullRing s.val hs) (P.fin s.val hs) (P.proj s.val hs)
      ((1 : A) ⊗ₜ[B] evalLinear W T e₀)) = _
  rw [(C.pullSection s.val hs).actualOuterEndPullbackAlg_on_markedProjector
    (C.pullRing s.val hs) (P.fin s.val hs) (P.proj s.val hs) j p e₀ j' p' e₀' mark mark' (readJ s) (readP s)]
  exact nativeActualEndOpenAlgebraCongr_eval aY T' e _

#print axioms ringIso_reads_global_structure_scalar
#print axioms ringIso_reads_global_marked_projector
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
