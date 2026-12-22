import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual one-element localization commutes with base change.
The outer square keeps the given four ring arrows on the nose. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

def nativeActualAwayRingMap (f : R →+* S) (d : R) :
    Localization.Away d →+* Localization.Away (f d) :=
  IsLocalization.Away.lift (S := Localization.Away d)
    (g := (algebraMap S (Localization.Away (f d))).comp f) d
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f d)) (f d))

theorem nativeActualAwayRingMap_reads (f : R →+* S) (d x : R) :
    nativeActualAwayRingMap f d (algebraMap R (Localization.Away d) x) =
      algebraMap S (Localization.Away (f d)) (f x) :=
  IsLocalization.Away.lift_eq (S := Localization.Away d)
    (g := (algebraMap S (Localization.Away (f d))).comp f) d
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f d)) (f d)) x

theorem nativeActualAwayRingIsPushout (f : R →+* S) (d : R) :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (algebraMap R (Localization.Away d)))
      (CommRingCat.ofHom (algebraMap S (Localization.Away (f d))))
      (CommRingCat.ofHom (nativeActualAwayRingMap f d)) := by
  let L := Localization.Away d
  let Q := Localization.Away (f d)
  refine { w := ?_, isColimit' := ?_ }
  · ext x
    exact (nativeActualAwayRingMap_reads f d x).symm
  · refine ⟨PushoutCocone.isColimitAux' _ (fun t => ?_)⟩
    have h (x : R) : t.inl.hom (f x) = t.inr.hom (algebraMap R L x) :=
      DFunLike.congr_fun (congrArg (fun q => q.hom) t.condition) x
    have u : IsUnit (t.inl.hom (f d)) := by
      rw [h d]
      exact (IsLocalization.Away.algebraMap_isUnit (S := L) d).map t.inr.hom
    let v : Q →+* t.pt := IsLocalization.Away.lift (S := Q) (g := t.inl.hom) (f d) u
    have hv (y : S) : v (algebraMap S Q y) = t.inl.hom y :=
      IsLocalization.Away.lift_eq (S := Q) (g := t.inl.hom) (f d) u y
    refine ⟨CommRingCat.ofHom v, ?_, ?_, ?_⟩
    · ext y
      exact hv y
    · change CommRingCat.ofHom (v.comp (nativeActualAwayRingMap f d)) = CommRingCat.ofHom t.inr.hom
      apply congrArg CommRingCat.ofHom
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      ext x
      change v (nativeActualAwayRingMap f d (algebraMap R L x)) = _
      rw [nativeActualAwayRingMap_reads, hv]
      exact h x
    · intro m hm _
      let mQ : Q →+* t.pt := m.hom
      change CommRingCat.ofHom mQ = CommRingCat.ofHom v
      apply congrArg (fun k : Q →+* t.pt => CommRingCat.ofHom k)
      apply IsLocalization.ringHom_ext (Submonoid.powers (f d))
      ext y
      change mQ (algebraMap S Q y) = v (algebraMap S Q y)
      have hm' : mQ (algebraMap S Q y) = t.inl.hom y :=
        DFunLike.congr_fun (congrArg (fun k => k.hom) hm) y
      exact hm'.trans (hv y).symm

#print axioms nativeActualAwayRingMap_reads
#print axioms nativeActualAwayRingIsPushout
end HigherReconstruction.D5ActualAffine
end
