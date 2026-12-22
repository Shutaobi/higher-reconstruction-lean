import HigherReconstruction.DiagonalSection31CFOriginalA5S2JointClosedCollarGaps31
import Mathlib.Topology.Order.DenselyOrdered

/-! Inward density in the native product coordinates of the real
collar. In contrast to perturbing all slots of an identified corner,
the tangential coordinate remains literally fixed. This applies to
the original gap open and any further open restriction of it. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Filter Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

theorem cf31A5JointAmbient_inwardAtFixedInner31
    (O : Set (CF31A5PositiveAmbient31 F)) (hO : IsOpen O)
    (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) (hr : 0 ≤ z.2)
    (W : Set (CF31A5PositiveAmbient31 F)) (hW : IsOpen W) (hw : z ∈ W) :
    ∃ t : ℝ, 0 < t ∧ (z.1,t) ∈ W ∧ (z.1,t) ∈ O := by
  rcases lt_or_eq_of_le hr with hp | he
  · exact ⟨z.2,hp,hw,hz⟩
  · let γ (t : ℝ) : CF31A5PositiveAmbient31 F := (z.1,t)
    have hc : Continuous γ := continuous_const.prodMk continuous_id
    have hγ : γ 0 = z := Prod.ext rfl he
    have hV : IsOpen (γ ⁻¹' (W ∩ O)) := (hW.inter hO).preimage hc
    have h0 : (0:ℝ) ∈ γ ⁻¹' (W ∩ O) := by
      change γ 0 ∈ W ∩ O
      rw [hγ]
      exact ⟨hw,hz⟩
    have hc0 : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by
      rw [closure_Ioi (0 : ℝ)]
      exact (show (0 : ℝ) ≤ 0 from le_rfl)
    obtain ⟨t,ht,htp⟩ := mem_closure_iff.mp hc0 (γ ⁻¹' (W ∩ O)) hV h0
    exact ⟨t,htp,ht.1,ht.2⟩

theorem cf31A5JointAmbient_inwardDense31
    (O : Set (CF31A5PositiveAmbient31 F)) (hO : IsOpen O) :
    let E := O ∩ {z : CF31A5PositiveAmbient31 F | 0 ≤ z.2}
    closure {z : E | 0 < z.val.2} = Set.univ := by
  intro E
  apply Set.eq_univ_of_forall
  intro z
  apply mem_closure_iff.mpr
  intro V hV hzV
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hV
  have hzW : z.val ∈ W := by
    change z ∈ (Subtype.val : E → CF31A5PositiveAmbient31 F) ⁻¹' W
    rw [he]
    exact hzV
  obtain ⟨t,ht,htW,htO⟩ :=
    cf31A5JointAmbient_inwardAtFixedInner31 F O hO z.val z.property.1 z.property.2 W hW hzW
  let u : E := ⟨(z.val.1,t),htO,ht.le⟩
  refine ⟨u,?_,ht⟩
  rw [← he]
  exact htW

variable (h : F.Clean) (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))

theorem cf31A5JointAmbientClosedCollar_inwardDense31 :
    closure {z : cf31A5JointAmbientClosedCollar31 F h ha y | 0 < z.val.2} = Set.univ :=
  cf31A5JointAmbient_inwardDense31 F (cf31A5JointAmbientGapOpen31 F h ha y)
    (cf31A5JointAmbientGapOpen_isOpen31 F h ha y)

#print axioms cf31A5JointAmbient_inwardAtFixedInner31
#print axioms cf31A5JointAmbient_inwardDense31
#print axioms cf31A5JointAmbientClosedCollar_inwardDense31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
