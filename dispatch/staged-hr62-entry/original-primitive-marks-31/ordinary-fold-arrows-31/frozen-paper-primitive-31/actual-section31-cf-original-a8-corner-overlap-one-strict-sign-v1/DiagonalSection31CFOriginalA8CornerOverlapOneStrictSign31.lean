import HigherReconstruction.DiagonalSection31CFOriginalA8CornerTransitionSign31
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-! Orientation in an actual original corner overlap. The signs of
the genuine forward jets, already proved nonvanishing up to the
corners, are fixed throughout a sufficiently small closed-sector
neighborhood by a single strictly inward orientation test. -/
noncomputable section
open scoped Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31OriginalA8_cornerSector_convex31 (C : Finset (Slot b n)) :
    Convex ℝ (cf31A8CornerSector C) := by
  intro x hx y hy a d ha hd _ i hi
  change 0 ≤ a * x i + d * y i
  exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hd (hy i hi))

private theorem cf31OriginalChart_continuousDet_forOrientation31 :
    Continuous (fun L : Chart ℝ b n →L[ℝ] Chart ℝ b n => L.det) := by
  classical
  let M (L : Chart ℝ b n →L[ℝ] Chart ℝ b n) : Matrix (Slot b n) (Slot b n) ℝ :=
    Matrix.of fun i j => L (Pi.single j 1) i
  have hM : Continuous M := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun L : Chart ℝ b n →L[ℝ] Chart ℝ b n => L (Pi.single j 1) i)
    have hL : Continuous (fun L : Chart ℝ b n →L[ℝ] Chart ℝ b n => L (Pi.single j 1)) := by
      fun_prop
    exact (continuous_apply i).comp hL
  have hdet (L : Chart ℝ b n →L[ℝ] Chart ℝ b n) : (M L).det = L.det := by
    change (LinearMap.toMatrix' (L : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n)).det = _
    exact LinearMap.det_toMatrix' _
  simpa only [hdet] using hM.matrix_det

theorem cf31OriginalA8_cornerTransition_oneStrictSign31
    (C : Finset (Slot b n)) (O P : Set (Chart ℝ b n)) (hO : IsOpen O) (hP : IsOpen P)
    (t u : Chart ℝ b n → Chart ℝ b n)
    (ht : ContDiffOn ℝ 1 t O) (hu : ContDiffOn ℝ 1 u P) (hmap : Set.MapsTo t O P)
    (hi : Set.EqOn (u ∘ t) id (O ∩ cf31A8CornerStrict C))
    (y : Chart ℝ b n) (hy : y ∈ O ∩ cf31A8CornerSector C) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ O ∧
      ∃ z ∈ Metric.ball y r ∩ cf31A8CornerStrict C,
        ∀ (sign : ℝ), 0 < sign * (fderiv ℝ t z).det →
          ∀ w ∈ Metric.ball y r ∩ cf31A8CornerSector C, 0 < sign * (fderiv ℝ t w).det := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hy.1)
  let B := Metric.ball y r
  have hyB : y ∈ B := Metric.mem_ball_self hr
  have hcl : y ∈ closure (B ∩ cf31A8CornerStrict C) :=
    cf31A8CornerSector_openPart_subset_closureStrict31 C B Metric.isOpen_ball ⟨hyB,hy.2⟩
  obtain ⟨z,hzB,hz⟩ := mem_closure_iff.mp hcl B Metric.isOpen_ball hyB
  refine ⟨r,hr,hsub,z,hz,?_⟩
  let S := B ∩ cf31A8CornerSector C
  have hS : S ⊆ O := fun _ h => hsub h.1
  have hconv : Convex ℝ S := (convex_ball y r).inter (cf31OriginalA8_cornerSector_convex31 C)
  have hzS : z ∈ S := ⟨hzB,cf31A8CornerStrict_subset_sector C hz.2⟩
  intro sign hsz w hw
  have hsign : sign ≠ 0 := by
    intro e
    rw [e,zero_mul] at hsz
    exact (lt_irrefl (0 : ℝ)) hsz
  let g : Chart ℝ b n → ℝ := fun v => sign * (fderiv ℝ t v).det
  have hg : ContinuousOn g S := (continuousOn_const.mul
    (cf31OriginalChart_continuousDet_forOrientation31.comp_continuousOn
      (ht.continuousOn_fderiv_of_isOpen hO le_rfl))).mono hS
  by_contra! hwneg
  have he : (0 : ℝ) ∈ Set.Icc (g w) (g z) := ⟨hwneg,hsz.le⟩
  obtain ⟨v,hv,hzero⟩ := hconv.isPreconnected.intermediate_value hw hzS hg he
  have hvn : (fderiv ℝ t v).det ≠ 0 :=
    cf31OriginalA8_cornerTransitionDet_ne31 C O P hO hP t u ht hu hmap hi v ⟨hS hv,hv.2⟩
  exact (mul_ne_zero hsign hvn) hzero

#print axioms cf31OriginalA8_cornerSector_convex31
#print axioms cf31OriginalA8_cornerTransition_oneStrictSign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
