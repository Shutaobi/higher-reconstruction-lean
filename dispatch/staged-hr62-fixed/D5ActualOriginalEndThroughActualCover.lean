import D5ActualRelativeAffineOriginalGlobalEndFaces
import D5ActualCechZeroOriginalEntry
import D5ActualCechSignedTraceComparison
import D5ActualCechOriginalAugmentationAlg

/-! Every actual old End(U) acts on the true global pullback by
the original affine chart maps. The global map is proved to be a
ring homomorphism using zero-kernel gluing and the genuine
multiplication-preserving zero-slot augmentation. -/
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

def originalEndToZeroCech : End U →+* Slots (NativeActualCechEndSlot L T) 0 where
  toFun f s := η.originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection W s.val)
    (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val) f
  map_zero' := funext fun s => map_zero (η.originalGlobalEndRingOnOpen _
    (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val))
  map_one' := funext fun s => map_one (η.originalGlobalEndRingOnOpen _
    (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val))
  map_add' f k := funext fun s => map_add (η.originalGlobalEndRingOnOpen _
    (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val)) f k
  map_mul' f k := funext fun s => map_mul (η.originalGlobalEndRingOnOpen _
    (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val)) f k

variable (P : NativeActualCechLocalizedFaces L T) (a : B →+* chartRing (⊤ : Y.Opens))

theorem originalEndToZeroCech_restrict_pair (f : End U) (s : Intersection m 1) (i : Face s.val) :
    letI : ∀ v, Module B (NativeActualCechEndSlot L T v) := fun v =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) T
    (P.nonemptyRestrictions a).asStrict.edges s.val i (η.originalEndToZeroCech same base f (face s i)) =
      η.originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection W s.val)
        (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 1))) (same s.val) f := by
  letI : ∀ v, Module B (NativeActualCechEndSlot L T v) := fun v =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) T
  let C := P.nonemptyRestrictions a
  let h := Finset.erase_subset i.val s.val
  have hs : (face s i).val.Nonempty := Finset.card_pos.mp ((face s i).property.symm ▸ Nat.succ_pos 0)
  have ht : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 1)
  refine (C.original_delta_only_nonempty 0 (η.originalEndToZeroCech same base f) s i).trans ?_
  change (P.face hs h).map
      (η.originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection W (face s i).val)
        (base (face s i).val hs) (same (face s i).val) f) =
    η.originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection W s.val) (base s.val ht) (same s.val) f
  exact η.originalGlobalEndRingOnOpen_face (nativeAtlasFiniteIntersection_subset W h) (base _ hs)
    (base _ ht) (same _) (same _) (nativeAtlasFiniteIntersection_subset L h)
    (P.denominators hs h) (P.ringLoc hs h) (P.modLoc hs h) (P.face hs h) f

theorem originalEndToZeroCech_closed (f : End U) :
    P.signedEndDelta a 0 (η.originalEndToZeroCech same base f) = 0 := by
  letI : ∀ v, Module B (NativeActualCechEndSlot L T v) := fun v =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) T
  apply (deltaZero_iff_equalActualFaces (P.nonemptyRestrictions a).asStrict.edges
    (η.originalEndToZeroCech same base f)).mpr
  intro s i i'
  exact (η.originalEndToZeroCech_restrict_pair same base P a f s i).trans
    (η.originalEndToZeroCech_restrict_pair same base P a f s i').symm

variable (cover : (⨆ k, L k) = ⊤)
variable (overlap : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))

def originalEndThroughActualCover (f : End U) : End T :=
  ((P.originalEntry_exact a cover overlap (η.originalEndToZeroCech same base f)).mp
    (η.originalEndToZeroCech_closed same base P a f)).choose

theorem originalEndThroughActualCover_reads (f : End U) :
    originalEntry (U:=L) (T:=T) (η.originalEndThroughActualCover same base P a cover overlap f) =
      η.originalEndToZeroCech same base f :=
  ((P.originalEntry_exact a cover overlap (η.originalEndToZeroCech same base f)).mp
    (η.originalEndToZeroCech_closed same base P a f)).choose_spec

def originalEndThroughActualCoverHom : End U →+* End T := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot L T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection L s) T
  let β := (nativeActualCechOriginalAugmentation T L a).toRingHom
  let F := η.originalEndThroughActualCover same base P a cover overlap
  let A := η.originalEndToZeroCech same base
  have βread (x : End T) : β x = originalEntry (U:=L) (T:=T) x :=
    funext fun s => nativeActualCechOriginalAugmentation_reads T L a x s
  have βinj : Function.Injective β := by
    intro x y hh
    exact P.originalEntry_injective a cover overlap
      ((βread x).symm.trans (hh.trans (βread y)))
  have read (x : End U) : β (F x) = A x :=
    (βread (F x)).trans (η.originalEndThroughActualCover_reads same base P a cover overlap x)
  refine
    { toFun := F
      map_zero' := βinj ((read 0).trans (A.map_zero.trans β.map_zero.symm))
      map_one' := βinj ((read 1).trans (A.map_one.trans β.map_one.symm))
      map_add' x y := βinj ((read (x+y)).trans ((A.map_add x y).trans
        ((congrArg₂ (·+·) (read x).symm (read y).symm).trans (β.map_add _ _).symm)))
      map_mul' x y := βinj ((read (x*y)).trans ((A.map_mul x y).trans
        ((congrArg₂ (·*·) (read x).symm (read y).symm).trans (β.map_mul _ _).symm))) }

theorem originalEndThroughActualCoverHom_reads (f : End U) (s : Intersection m 0) :
    evalLinear (nativeActualCechZeroOpen L s) T (η.originalEndThroughActualCoverHom same base P a cover overlap f) =
      η.originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection W s.val)
        (base s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))) (same s.val) f :=
  congrFun (η.originalEndThroughActualCover_reads same base P a cover overlap f) s

#print axioms originalEndToZeroCech
#print axioms originalEndToZeroCech_closed
#print axioms originalEndThroughActualCoverHom
#print axioms originalEndThroughActualCoverHom_reads
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
