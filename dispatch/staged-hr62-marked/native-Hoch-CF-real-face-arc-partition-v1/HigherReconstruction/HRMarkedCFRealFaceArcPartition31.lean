import HigherReconstruction.DiagonalAngularFaceParametricProduct

/-! Exact original Type-(a) arc partition and zero-aerial cases.
The no-outgoing-escape clean condition gives the partition into actual
inside and outside arcs; dimension then forces two ground points in a
zero-aerial factor. No boundary integral is needed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus
open Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 130000

def cfRealFaceOuterArcset31 : Finset (Arc b m) :=
  G.arcs.filter fun a => a.1 ∉ F.aerials

theorem cfRealFaceActualArcPartition31 (h : F.Clean) :
    F.inner ∪ cfRealFaceOuterArcset31 F = G.arcs := by
  ext a
  constructor
  · intro p
    rcases Finset.mem_union.mp p with p|p
    · exact (Finset.mem_filter.mp p).1
    · exact (Finset.mem_filter.mp p).1
  · intro ha
    by_cases hs : a.1 ∈ F.aerials
    · have hi : inside F.aerials F.grounds a.2 := by
        by_contra hn
        exact h.2.1 ⟨a,ha⟩ ⟨hs,hn⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hs,hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hs⟩)

theorem cfRealFaceArcDisjoint31 : Disjoint F.inner (cfRealFaceOuterArcset31 F) :=
  Finset.disjoint_left.mpr fun _ i o => (Finset.mem_filter.mp o).2 (Finset.mem_filter.mp i).2.1

theorem cfRealFaceOuterDimActual31 (h : F.Clean) :
    (cfRealFaceOuterArcset31 F).card = F.outerdim := by
  have q : F.inner.card + (cfRealFaceOuterArcset31 F).card = G.arcs.card := by
    rw [← Finset.card_union_of_disjoint (cfRealFaceArcDisjoint31 F),cfRealFaceActualArcPartition31 F h]
  have d := F.dimension
  rw [h.1] at q
  omega

theorem cfRealFaceInnerGround_actual31 (h : F.Clean) (hz : F.aerials.card = 0) :
    F.grounds.card = 2 ∧ F.inner = ∅ := by
  have e : F.aerials = ∅ := Finset.card_eq_zero.mp hz
  have f : F.inner = ∅ := by simp [RealFace.inner,FaceCensus.internal,e]
  have n := F.nontrivial
  have q := h.1
  rw [f,Finset.card_empty] at q
  unfold RealFace.innerdim at q
  exact ⟨by omega,f⟩

theorem cfRealFaceOuterGround_actual31 (h : F.Clean) (hz : b+1-F.aerials.card = 0) :
    m-F.grounds.card+1 = 2 ∧ cfRealFaceOuterArcset31 F = ∅ := by
  have le : F.aerials.card ≤ b+1 := by simpa using F.aerials.card_le_univ
  have cf : F.aerials.card = Fintype.card (Fin (b+1)) := by
    rw [Fintype.card_fin]
    omega
  have e : F.aerials = Finset.univ := Finset.eq_univ_of_card F.aerials cf
  have f : cfRealFaceOuterArcset31 F = ∅ := by simp [cfRealFaceOuterArcset31,e]
  have n := F.quotient_nontrivial
  have q := cfRealFaceOuterDimActual31 F h
  rw [f,Finset.card_empty] at q
  unfold RealFace.outerdim at q
  exact ⟨by omega,f⟩

theorem cfRealFaceInnerGround_factor31 (h : F.Clean) (hz : F.aerials.card = 0) :
    Nonempty (Factor F.aerials.card F.grounds.card) := by
  rw [hz,(cfRealFaceInnerGround_actual31 F h hz).1]
  exact ⟨Factor.ground⟩

theorem cfRealFaceOuterGround_factor31 (h : F.Clean) (hz : b+1-F.aerials.card = 0) :
    Nonempty (Factor (b+1-F.aerials.card) (m-F.grounds.card+1)) := by
  rw [hz,(cfRealFaceOuterGround_actual31 F h hz).1]
  exact ⟨Factor.ground⟩

#print axioms cfRealFaceActualArcPartition31
#print axioms cfRealFaceOuterDimActual31
#print axioms cfRealFaceInnerGround_factor31
#print axioms cfRealFaceOuterGround_factor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
