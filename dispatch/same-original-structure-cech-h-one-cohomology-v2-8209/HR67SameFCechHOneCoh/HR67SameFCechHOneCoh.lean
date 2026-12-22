import HigherReconstruction.HR67SameFCanonicalCechFrame
import HigherReconstruction.D5GeoCechPositive

/-! For the same original f and U, the degree-one boundary is the
actual signed δ₀ landing in the kernel of actual δ₁. Thus the usual
cycles/boundaries quotient used by the named Čech comparison is the
project's literal Coh, keeping each cycle representative. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens) (L : X.Modules)

def nativeSameFCechHOneBoundary :
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    let D := nativeSameFCechSectionRestrictions f U L
    Slots (NativeSameFSectionSlot U L) 0 →ₗ[R] LinearMap.ker (delta D.asStrict.edges 1) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  let D := nativeSameFCechSectionRestrictions f U L
  change Slots (NativeSameFSectionSlot U L) 0 →ₗ[R] LinearMap.ker (delta D.asStrict.edges 1)
  refine (delta D.asStrict.edges 0).codRestrict _ (fun x => ?_)
  change delta D.asStrict.edges 1 (delta D.asStrict.edges 0 x) = 0
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun (D.nonempty_original_delta_square 0) x

theorem nativeSameFCechHOneBoundary_range :
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    let D := nativeSameFCechSectionRestrictions f U L
    LinearMap.range (nativeSameFCechHOneBoundary f U L) =
      (LinearMap.range (delta D.asStrict.edges 0)).comap
        (LinearMap.ker (delta D.asStrict.edges 1)).subtype := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  let D := nativeSameFCechSectionRestrictions f U L
  change LinearMap.range (nativeSameFCechHOneBoundary f U L) =
    (LinearMap.range (delta D.asStrict.edges 0)).comap (LinearMap.ker (delta D.asStrict.edges 1)).subtype
  apply Submodule.ext
  intro z
  change (∃ w, nativeSameFCechHOneBoundary f U L w = z) ↔
    ∃ w, delta D.asStrict.edges 0 w = z.val
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w, congrArg Subtype.val h⟩
  · rintro ⟨w, h⟩
    exact ⟨w, Subtype.ext h⟩

def nativeSameFCechHOneCohEquiv :
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    let D := nativeSameFCechSectionRestrictions f U L
    (LinearMap.ker (delta D.asStrict.edges 1) ⧸ LinearMap.range (nativeSameFCechHOneBoundary f U L))
      ≃ₗ[R] Coh (delta D.asStrict.edges 0) (delta D.asStrict.edges 1) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  exact Submodule.quotEquivOfEq _ _ (nativeSameFCechHOneBoundary_range f U L)

theorem nativeSameFCechHOneCohEquiv_mk :
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    let D := nativeSameFCechSectionRestrictions f U L
    ∀ z : LinearMap.ker (delta D.asStrict.edges 1),
      nativeSameFCechHOneCohEquiv f U L ((LinearMap.range (nativeSameFCechHOneBoundary f U L)).mkQ z) =
        ((LinearMap.range (delta D.asStrict.edges 0)).comap
          (LinearMap.ker (delta D.asStrict.edges 1)).subtype).mkQ z := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  let D := nativeSameFCechSectionRestrictions f U L
  let fromBoundary := LinearMap.range (nativeSameFCechHOneBoundary f U L)
  let toBoundary := (LinearMap.range (delta D.asStrict.edges 0)).comap
    (LinearMap.ker (delta D.asStrict.edges 1)).subtype
  change ∀ z : LinearMap.ker (delta D.asStrict.edges 1),
    nativeSameFCechHOneCohEquiv f U L (fromBoundary.mkQ z) = toBoundary.mkQ z
  intro z
  exact Submodule.quotEquivOfEq_mk fromBoundary toBoundary
    (nativeSameFCechHOneBoundary_range f U L) z

#print axioms nativeSameFCechHOneBoundary_range
#print axioms nativeSameFCechHOneCohEquiv_mk
end HigherReconstruction.D5ActualAffine
end
