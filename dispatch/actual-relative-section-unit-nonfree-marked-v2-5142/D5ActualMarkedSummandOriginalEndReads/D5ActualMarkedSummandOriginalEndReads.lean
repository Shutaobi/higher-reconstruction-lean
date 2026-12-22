import D5ActualRelativeSectionUnitMarkedSummandFaces
import D5ActualOriginalEndThroughActualCover

/-! Discharge the split-unit intertwining on each actual original
singleton chart using the genuine glued End transport. This applies
to every prescribed original endomorphism, hence every CBH vertex. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}

theorem intertwinesMarkAt_of_exact_originalEndRead
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens)
    (base : η.IsActualAffineBaseChange W)
    {L : Y.Opens} (same : g ⁻¹ᵁ W = L) (e : End U) (e' : End T)
    (h : evalLinear L T e' = η.originalGlobalEndRingOnOpen W base same e) :
    η.IntertwinesOriginalMarkAt (e := e) (e' := e') W := by
  subst L
  rw [η.originalGlobalEndRingOnOpen_reads] at h
  intro x
  change evalLinear (g ⁻¹ᵁ W) T e' (η.nat.app (op W) x) = η.nat.app (op W) (evalLinear W U e x)
  rw [h]
  exact η.originalEndOnAffine_reads W base (evalLinear W U e) x

variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}

theorem originalEndThroughActualCoverHom_intertwinesMarkAt
    (η : NativeActualRelativeSectionUnit g U T)
    (same : ∀ s, g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection L s)
    (base : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s))
    (P : NativeActualCechLocalizedFaces L T) (a : B →+* chartRing (⊤ : Y.Opens))
    (cover : (⨆ k, L k) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (f : End U) (s : Intersection m 0) :
    η.IntertwinesOriginalMarkAt (e := f)
      (e' := η.originalEndThroughActualCoverHom same base P a cover overlap f)
      (nativeAtlasFiniteIntersection W s.val) :=
  η.intertwinesMarkAt_of_exact_originalEndRead (nativeAtlasFiniteIntersection W s.val)
    (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val) f _
    (η.originalEndThroughActualCoverHom_reads same base P a cover overlap f s)

#print axioms intertwinesMarkAt_of_exact_originalEndRead
#print axioms originalEndThroughActualCoverHom_intertwinesMarkAt
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
