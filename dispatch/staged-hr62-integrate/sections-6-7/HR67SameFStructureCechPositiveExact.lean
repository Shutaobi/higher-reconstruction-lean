import HigherReconstruction.HR67SameFCanonicalCechFrame
import HigherReconstruction.JEPositive

/-! Positive exactness on the literal signed structure-sheaf cochains
of the same f and U. The canonical-sheaf Coh term is the only vanishing
input. Both signed maps and the commuting frames are the existing ones. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)
  {L : X.Modules} (e : nativeStructureModule X ≅ L)

theorem nativeSameFStructureCech_positiveExactOfCanonical :
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let Dω := nativeSameFCechSectionRestrictions f U L
    let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
    ∀ n, Subsingleton (Coh (delta Dω.asStrict.edges n) (delta Dω.asStrict.edges (n+1))) →
      Function.Exact (delta DO.asStrict.edges n) (delta DO.asStrict.edges (n+1)) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let Dω := nativeSameFCechSectionRestrictions f U L
  let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  change ∀ n, Subsingleton (Coh (delta Dω.asStrict.edges n) (delta Dω.asStrict.edges (n+1))) →
    Function.Exact (delta DO.asStrict.edges n) (delta DO.asStrict.edges (n+1))
  intro n h
  have sq (x : Slots (NativeSameFSectionSlot U L) n) :
      delta Dω.asStrict.edges (n+1) (delta Dω.asStrict.edges n x) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (Dω.nonempty_original_delta_square n) x
  exact HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime.Sections.trivialize
    (nativeSameFCanonicalCechFrame f U e n)
    (nativeSameFCanonicalCechFrame f U e (n+1))
    (nativeSameFCanonicalCechFrame f U e (n+2))
    (nativeSameFCanonicalCechFrame_comm f U e n)
    (nativeSameFCanonicalCechFrame_comm f U e (n+1)) sq h

#print axioms nativeSameFStructureCech_positiveExactOfCanonical
end HigherReconstruction.D5ActualAffine
end
