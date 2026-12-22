import HigherReconstruction.HR67SameFOriginalCoverGammaRestriction
import HigherReconstruction.JEAugment

/-! Assemble the legacy Cover from the checked restrictions and signed
differentials on the literal same f and U. The given global e is the
frame on the actual L; this construction neither supplies a dualizing
realization of L nor asserts positive vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)

def nativeSameFOriginalJEAugmentCover {L : X.Modules}
    (e : nativeStructureModule X ≅ L) (cover : (⨆ i, U i) = ⊤) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime.Sections.Cover
      R (NativeSameFGlobalSectionRing X)
      (Slots (NativeSameFSectionSlot U (nativeStructureModule X)) 0)
      (Slots (NativeSameFSectionSlot U L) 0)
      (fun n => Slots (NativeSameFSectionSlot U (nativeStructureModule X)) (n+1))
      (fun n => Slots (NativeSameFSectionSlot U L) (n+1)) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  let DL := nativeSameFCechSectionRestrictions f U L
  obtain ⟨hinj, hex⟩ := nativeSameFOriginalCoverJ_exact f U cover
  exact {
    j := nativeSameFOriginalCoverJ f U
    d₀ := delta DO.asStrict.edges 0
    d := fun n => delta DO.asStrict.edges (n+1)
    w₀ := delta DL.asStrict.edges 0
    w := fun n => delta DL.asStrict.edges (n+1)
    restrict := hinj
    glue := hex
    square₀ := fun x => by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (DL.nonempty_original_delta_square 0) x
    square := fun n x => by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun (DL.nonempty_original_delta_square (n+1)) x
    frame₀ := nativeSameFCanonicalCechFrame f U e 0
    frame := fun n => nativeSameFCanonicalCechFrame f U e (n+1)
    comm₀ := nativeSameFCanonicalCechFrame_comm f U e 0
    comm := fun n => nativeSameFCanonicalCechFrame_comm f U e (n+1) }

#print axioms nativeSameFOriginalJEAugmentCover
end HigherReconstruction.D5ActualAffine
end
