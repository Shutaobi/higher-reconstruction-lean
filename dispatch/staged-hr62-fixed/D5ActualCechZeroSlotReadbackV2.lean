import D5ActualCechEndSectionFaces
import D5ActualCechZeroOverlapGlue

/-! The degree-zero slots are the literal singleton opens of the same
atlas. A face applied to their readings is the local End's own value
on the actual intersection. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ}

def nativeActualCechZeroSlot (i : Fin m) : Intersection m 0 :=
  ⟨{i}, Finset.card_singleton i⟩

abbrev nativeActualCechZeroOpen (U : Fin m → X.Opens) (s : Intersection m 0) : X.Opens :=
  nativeAtlasFiniteIntersection U s.val

theorem nativeActualCechZeroOpen_mk (U : Fin m → X.Opens) (i : Fin m) :
    nativeActualCechZeroOpen U (nativeActualCechZeroSlot i) = U i :=
  Finset.inf_singleton

theorem nativeActualCechZeroOpen_cover (U : Fin m → X.Opens) (cover : (⨆ i, U i) = ⊤) :
    (⨆ s, nativeActualCechZeroOpen U s) = ⊤ := by
  apply top_unique
  rw [← cover]
  apply iSup_le
  intro i
  rw [← nativeActualCechZeroOpen_mk U i]
  exact le_iSup (nativeActualCechZeroOpen U) (nativeActualCechZeroSlot i)

namespace NativeActualCechLocalizedFaces
variable {U : Fin m → X.Opens} {T : X.Modules} (P : NativeActualCechLocalizedFaces U T)
variable {B : Type u} [CommRing B] (a : B →+* chartRing (⊤ : X.Opens))

theorem zeroFace_reads_atlasLocalEnd :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    ∀ (v : Slots (NativeActualCechEndSlot U T) 0)
      (p : ∀ s : Intersection m 0, AtlasLocalEnd T (nativeActualCechZeroOpen U s))
      (_same : ∀ s, v s = (p s).on (nativeActualCechZeroOpen U s) le_rfl)
      (s : Intersection m 1) (i : Face s.val),
      (P.nonemptyRestrictions a).asStrict.edges s.val i (v (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i)) =
        (p (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i)).on (nativeAtlasFiniteIntersection U s.val)
          (nativeAtlasFiniteIntersection_subset U (Finset.erase_subset i.val s.val)) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  intro v p same s i
  let e := HigherReconstruction.D5Contact.Formal.Geometry.Cech.face s i
  let W := nativeAtlasFiniteIntersection U s.val
  let V := nativeActualCechZeroOpen U e
  have hn : e.val.Nonempty := Finset.card_pos.mp (by rw [e.property]; exact Nat.succ_pos 0)
  let h : e.val ⊆ s.val := Finset.erase_subset i.val s.val
  let hVW : W ≤ V := nativeAtlasFiniteIntersection_subset U h
  let R := P.nonemptyRestrictions a
  calc
    _ = R.restrict hn h (v e) := R.original_delta_only_nonempty 0 v s i
    _ = R.restrict hn h ((p e).on V le_rfl) := congrArg (fun z => R.restrict hn h z) (same e)
    _ = (p e).on W hVW :=
      nativeActualEndLocalization_reads_atlasLocalEnd V W hVW (P.denominators hn h)
        (P.ringLoc hn h) (P.modLoc hn h) (P.face hn h) (p e)

#print axioms nativeActualCechZeroOpen_mk
#print axioms nativeActualCechZeroOpen_cover
#print axioms zeroFace_reads_atlasLocalEnd
end NativeActualCechLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
