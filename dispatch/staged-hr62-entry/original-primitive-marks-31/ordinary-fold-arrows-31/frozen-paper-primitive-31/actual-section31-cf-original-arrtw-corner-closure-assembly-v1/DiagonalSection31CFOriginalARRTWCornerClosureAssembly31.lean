import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import HigherReconstruction.DiagonalSection31CFOriginalA8CornerSectorInwardDense31

/-! A given local chart's actual aligned normalized leaf factors
determine its map to the original all-subset range closure. The
domain remains its own relative corner sector. Closure membership
is proved using the existing strictly inward chart density. No map
to the closure, smooth structure on its product, or face theorem
is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Filter Topology
variable {b n : ℕ}

theorem cf31ARRTW_originalCornerRestrictionDense31
    (C : Finset (Slot b n)) (O : Set (Chart ℝ b n)) (hO : IsOpen O) :
    let E := O ∩ cf31A8CornerSector C
    let D := {y : E | y.val ∈ cf31A8CornerStrict C}
    closure D = Set.univ := by
  intro E D
  apply Set.eq_univ_of_forall
  intro y
  apply mem_closure_iff.mpr
  intro V hV hyV
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hV
  have hyW : y.val ∈ W := by
    change y ∈ (Subtype.val : E → Chart ℝ b n) ⁻¹' W
    rw [he]
    exact hyV
  have hyc : y.val ∈ closure (O ∩ cf31A8CornerStrict C) :=
    cf31A8CornerSector_openPart_subset_closureStrict31 C O hO y.property
  obtain ⟨z,hzW,hzD⟩ := mem_closure_iff.mp hyc W hW hyW
  let Z : E := ⟨z,⟨hzD.1,cf31A8CornerStrict_subset_sector C hzD.2⟩⟩
  refine ⟨Z,?_,hzD.2⟩
  rw [← he]
  exact hzW

/-- Continuity of the whole fixed-label tuple in its actual induced
topology follows from continuity of all its ordinary coordinates. -/
theorem cf31ARRTW_originalCornerProductContinuous31
    (E : Set (Chart ℝ b n)) (F : E → CF31ARRTWEllipsoidProduct31 b n)
    (hF : ∀ (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val),
      Continuous (fun y : E => (F y S).val i)) :
    Continuous F := by
  apply continuous_pi
  intro S
  unfold cf31ARRTWEllipsoidTopology31
  exact continuous_induced_rng.mpr (continuous_pi (hF S))

/-- The map on the actual relative chart lands in the range closure
of the same ordered doubled open tuple. The read hread is the given
strict-graft coordinate equation, indexed by every original leaf. -/
theorem cf31ARRTW_originalCornerClosure31
    (C : Finset (Slot b n)) (O : Set (Chart ℝ b n)) (hO : IsOpen O)
    (F : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) → CF31ARRTWEllipsoidProduct31 b n)
    (hF : ∀ (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val),
      Continuous (fun y : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) => (F y S).val i))
    (U : {y : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) // y.val ∈ cf31A8CornerStrict C} →
      CFConfPlus31 ℝ b n)
    (hread : ∀ (y : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)))
      (hy : y.val ∈ cf31A8CornerStrict C) (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val),
      (F y S).val i = (cf31ARRTWOpenEllipsoid31 (U ⟨y,hy⟩) S).val i) :
    ∃ κ : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) →
        cf31ARRTWOpenEllipsoidClosure31 b n,
      Continuous κ ∧ (∀ y, (κ y).val = F y) := by
  let E := O ∩ cf31A8CornerSector C
  let D : Set E := {y | y.val ∈ cf31A8CornerStrict C}
  let H : Set E := F ⁻¹' cf31ARRTWOpenEllipsoidClosure31 b n
  have hf : Continuous F := cf31ARRTW_originalCornerProductContinuous31 E F hF
  have hH : IsClosed H := isClosed_closure.preimage hf
  have hbase : D ⊆ H := by
    intro y hy
    change F y ∈ cf31ARRTWOpenEllipsoidClosure31 b n
    apply subset_closure
    refine ⟨U ⟨y,hy⟩,?_⟩
    funext S
    apply Subtype.ext
    funext i
    exact (hread y hy S i).symm
  have hDense : closure D = Set.univ := cf31ARRTW_originalCornerRestrictionDense31 C O hO
  have htotal (y : E) : F y ∈ cf31ARRTWOpenEllipsoidClosure31 b n :=
    closure_minimal hbase hH (by rw [hDense]; exact Set.mem_univ y)
  let κ (y : E) : cf31ARRTWOpenEllipsoidClosure31 b n := ⟨F y,htotal y⟩
  exact ⟨κ,continuous_induced_rng.mpr hf,fun _ => rfl⟩

#print axioms cf31ARRTW_originalCornerRestrictionDense31
#print axioms cf31ARRTW_originalCornerClosure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
