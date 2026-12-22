import HigherReconstruction.HRMarkedCFKontsevichActualS1MarkerCount31
import HigherReconstruction.DiagonalAngularFaceCensus

/-! Literal S1 outside labels for every original parent arc. The
fresh collapse marker is aerial. No proper outer arc is replaced
by a loop, except a genuine inside arc which is not an outer arc. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ}
set_option maxHeartbeats 1350000

abbrev CFOriginalS1OutsideVertex31 {b : ℕ} (A : Finset (Fin (b+1))) (m : ℕ) :=
  CFOriginalS1OuterLabels31 A ⊕ Fin m

def cfOriginalS1AerialMark31 (A : Finset (Fin (b+1))) (m : ℕ) :
    CFOriginalS1OutsideVertex31 A m :=
  .inl (.inr ())

def cfOriginalS1DecodeOuter31 (A : Finset (Fin (b+1))) :
    Vertex b m → CFOriginalS1OutsideVertex31 A m
  | .inl i => if h : i ∈ A then cfOriginalS1AerialMark31 A m else .inl (.inl ⟨i,h⟩)
  | .inr j => .inr j

theorem cfOriginalS1DecodeOutside_proper31 (A : Finset (Fin (b+1))) (e : Arc b m)
    (hp : e.2 ≠ .inl e.1) (ho : ¬ (e.1 ∈ A ∧ inside A ∅ e.2)) :
    cfOriginalS1DecodeOuter31 A e.2 ≠ cfOriginalS1DecodeOuter31 A (.inl e.1) := by
  rcases e with ⟨i,j⟩
  cases j with
  | inl j =>
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · exact (ho ⟨hi,hj⟩).elim
      · simp [cfOriginalS1DecodeOuter31,cfOriginalS1AerialMark31,hi,hj]
    · by_cases hj : j ∈ A
      · simp [cfOriginalS1DecodeOuter31,cfOriginalS1AerialMark31,hi,hj]
      · intro hh
        have hsub : (⟨j,hj⟩ : {i : Fin (b+1) // i ∉ A}) = ⟨i,hi⟩ := by
          exact Sum.inl.inj (Sum.inl.inj (by
            simpa only [cfOriginalS1DecodeOuter31,dif_neg hi,dif_neg hj] using hh))
        exact hp (congrArg Sum.inl (congrArg Subtype.val hsub))
  | inr j =>
    by_cases hi : i ∈ A
    · simp [cfOriginalS1DecodeOuter31,cfOriginalS1AerialMark31,hi]
    · simp [cfOriginalS1DecodeOuter31,hi]

theorem cfOriginalS1OriginalOutsideArc_proper31 (A : Finset (Fin (b+1))) {G : Codim b m}
    (e : ↥G.arcs) (he : e.val ∉ internal G A ∅) :
    cfOriginalS1DecodeOuter31 A e.val.2 ≠ cfOriginalS1DecodeOuter31 A (.inl e.val.1) :=
  cfOriginalS1DecodeOutside_proper31 A e.val (G.proper e.val e.property)
    (fun h => he (Finset.mem_filter.mpr ⟨e.property,h⟩))

#print axioms cfOriginalS1DecodeOutside_proper31
#print axioms cfOriginalS1OriginalOutsideArc_proper31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
