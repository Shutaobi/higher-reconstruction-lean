import D5ActualMarkedSummandOriginalEndReads

/-! The identical global original endomorphism reads on every nonempty
affine atlas intersection, not merely on its singleton cover. This uses
the already verified uniqueness of the real section localization. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
variable (η : NativeActualRelativeSectionUnit g U T)
variable (same : ∀ s, g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection L s)
variable (base : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s))
variable (P : NativeActualCechLocalizedFaces L T) (a : B →+* chartRing (⊤ : Y.Opens))
variable (cover : (⨆ k, L k) = ⊤)
variable (overlap : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))

theorem originalEndThroughActualCoverHom_reads_nonempty
    (f : End U) (s : Finset (Fin m)) (hs : s.Nonempty) :
    evalLinear (nativeAtlasFiniteIntersection L s) T (η.originalEndThroughActualCoverHom same base P a cover overlap f) =
      η.originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection W s) (base s hs) (same s) f := by
  have hs' : ∃ i : Fin m, i ∈ s := hs
  obtain ⟨i, hi⟩ := hs'
  let j : Finset (Fin m) := {i}
  let k : Intersection m 0 := ⟨j, by simp [j]⟩
  have hj : j.Nonempty := ⟨i, Finset.mem_singleton_self i⟩
  have sub : j ⊆ s := Finset.singleton_subset_iff.mpr hi
  let V := nativeAtlasFiniteIntersection L j
  let O := nativeAtlasFiniteIntersection L s
  let leO : O ≤ V := nativeAtlasFiniteIntersection_subset L sub
  let ρ := P.face hj sub
  let e := η.originalEndThroughActualCoverHom same base P a cover overlap f
  have readV : evalLinear V T e =
      η.originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection W j) (base j hj) (same j) f :=
    η.originalEndThroughActualCoverHom_reads same base P a cover overlap f k
  have readO : ρ.map (evalLinear V T e) = evalLinear O T e := by
    obtain ⟨_, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen V O leO T
      (P.denominators hj sub) (P.ringLoc hj sub) (P.modLoc hj sub) (evalLinear V T e)
    exact (unique _ (ρ.reads _)).trans
      (unique _ (fun x => (evalLinear_restrict V O leO T e x).symm)).symm
  exact readO.symm.trans ((congrArg (fun z => ρ.map z) readV).trans
    (η.originalGlobalEndRingOnOpen_face (nativeAtlasFiniteIntersection_subset W sub)
      (base j hj) (base s hs) (same j) (same s) leO (P.denominators hj sub)
      (P.ringLoc hj sub) (P.modLoc hj sub) ρ f))

theorem originalEndThroughActualCoverHom_intertwinesMarkAt_nonempty
    (f : End U) (s : Finset (Fin m)) (hs : s.Nonempty) :
    η.IntertwinesOriginalMarkAt (e := f)
      (e' := η.originalEndThroughActualCoverHom same base P a cover overlap f)
      (nativeAtlasFiniteIntersection W s) :=
  η.intertwinesMarkAt_of_exact_originalEndRead (nativeAtlasFiniteIntersection W s)
    (base s hs) (same s) f _
    (η.originalEndThroughActualCoverHom_reads_nonempty same base P a cover overlap f s hs)

#print axioms originalEndThroughActualCoverHom_reads_nonempty
#print axioms originalEndThroughActualCoverHom_intertwinesMarkAt_nonempty
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
