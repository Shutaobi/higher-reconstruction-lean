import D5ActualPullbackOldAffineMarkFaces
import D5ActualCechSignedTraceComparison
import D5ActualCechZeroOriginalEntry

/-! The actual old marked projector gives a zero cycle in the genuine
ordered End Čech complex, and hence a unique global endomorphism of
each actual target pullback. Its read on each singleton is fixed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
variable (η : NativeActualRelativeSectionUnit g U T)
variable (same : ∀ s, g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection L s)
variable (base : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s))
variable (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)

def actualPulledOriginalMark_cocycles :
    Slots (NativeActualCechEndSlot L T) 0 :=
  fun s => actualPullbackOldAffineMarkOnOpen (nativeAtlasFiniteIntersection W s.val) j p η
    (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val)

variable (P : NativeActualCechLocalizedFaces L T) (a : B →+* chartRing (⊤ : Y.Opens))

theorem actualPulledOriginalMark_restrict_to_pair (s : Intersection m 1) (i : Face s.val) :
    letI : ∀ v, Module B (NativeActualCechEndSlot L T v) := fun v =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) T
    (P.nonemptyRestrictions a).asStrict.edges s.val i
      (actualPulledOriginalMark_cocycles η same base j p (face s i)) =
      actualPullbackOldAffineMarkOnOpen (nativeAtlasFiniteIntersection W s.val) j p η
        (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 1))) (same s.val) := by
  letI : ∀ v, Module B (NativeActualCechEndSlot L T v) := fun v =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) T
  let R := P.nonemptyRestrictions a
  let h := Finset.erase_subset i.val s.val
  have hs : (face s i).val.Nonempty := Finset.card_pos.mp ((face s i).property.symm ▸ Nat.succ_pos 0)
  have ht : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 1)
  refine (R.original_delta_only_nonempty 0 (actualPulledOriginalMark_cocycles η same base j p) s i).trans ?_
  change (P.face hs h).map
      (actualPullbackOldAffineMarkOnOpen (nativeAtlasFiniteIntersection W (face s i).val) j p η
        (base (face s i).val hs) (same (face s i).val)) =
    actualPullbackOldAffineMarkOnOpen (nativeAtlasFiniteIntersection W s.val) j p η (base s.val ht) (same s.val)
  exact actualPullbackOldAffineMarkOnOpen_face η j p (nativeAtlasFiniteIntersection_subset W h)
    (base _ hs) (base _ ht) (same _) (same _) (nativeAtlasFiniteIntersection_subset L h)
    (P.denominators hs h) (P.ringLoc hs h) (P.modLoc hs h) (P.face hs h)

theorem actualPulledOriginalMark_closed :
    P.signedEndDelta a 0 (actualPulledOriginalMark_cocycles η same base j p) = 0 := by
  letI : ∀ v, Module B (NativeActualCechEndSlot L T v) := fun v =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) T
  apply (deltaZero_iff_equalActualFaces (P.nonemptyRestrictions a).asStrict.edges
    (actualPulledOriginalMark_cocycles η same base j p)).mpr
  intro s i i'
  exact (actualPulledOriginalMark_restrict_to_pair η same base j p P a s i).trans
    (actualPulledOriginalMark_restrict_to_pair η same base j p P a s i').symm

variable (cover : (⨆ k, L k) = ⊤)
variable (overlap : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))

def actualPulledOriginalMark_global : End T :=
  ((P.originalEntry_exact a cover overlap (actualPulledOriginalMark_cocycles η same base j p)).mp
    (actualPulledOriginalMark_closed η same base j p P a)).choose

theorem actualPulledOriginalMark_global_reads (s : Intersection m 0) :
    evalLinear (nativeActualCechZeroOpen L s) T (actualPulledOriginalMark_global η same base j p P a cover overlap) =
      actualPullbackOldAffineMarkOnOpen (nativeAtlasFiniteIntersection W s.val) j p η
        (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val) :=
  congrFun ((P.originalEntry_exact a cover overlap (actualPulledOriginalMark_cocycles η same base j p)).mp
    (actualPulledOriginalMark_closed η same base j p P a)).choose_spec s

#print axioms actualPulledOriginalMark_restrict_to_pair
#print axioms actualPulledOriginalMark_closed
#print axioms actualPulledOriginalMark_global_reads
end HigherReconstruction.D5ActualAffine
end
