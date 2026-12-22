import HigherReconstruction.DiagonalSection31CFOriginalA8CornerTransitionJet31
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.OrderClosed

/-! The sign of the derivative of a genuine corner transition is the
same on the given boundary point as on its strictly inward overlap.
No determinant-one condition and no choice of orientation on a
singular coordinate closure are used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Topology

variable {b n : ℕ}

private theorem cf31OriginalChart_continuousDet31 :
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
  have hdet (L : Chart ℝ b n →L[ℝ] Chart ℝ b n) :
      (M L).det = L.det := by
    change (LinearMap.toMatrix' (L : Chart ℝ b n →ₗ[ℝ] Chart ℝ b n)).det = _
    exact LinearMap.det_toMatrix' _
  simpa only [hdet] using hM.matrix_det

theorem cf31OriginalA8_cornerTransitionSignedDet_pos31
    (C : Finset (Slot b n)) (O P : Set (Chart ℝ b n)) (hO : IsOpen O) (hP : IsOpen P)
    (t u : Chart ℝ b n → Chart ℝ b n)
    (ht : ContDiffOn ℝ 1 t O) (hu : ContDiffOn ℝ 1 u P) (hmap : Set.MapsTo t O P)
    (hi : Set.EqOn (u ∘ t) id (O ∩ cf31A8CornerStrict C))
    (sign : ℝ) (hsign : sign ≠ 0)
    (hs : ∀ x ∈ O ∩ cf31A8CornerStrict C, 0 < sign * (fderiv ℝ t x).det)
    (y : Chart ℝ b n) (hy : y ∈ O ∩ cf31A8CornerSector C) :
    0 < sign * (fderiv ℝ t y).det := by
  let g : Chart ℝ b n → ℝ := fun x => sign * (fderiv ℝ t x).det
  have hg : ContinuousOn g O :=
    continuousOn_const.mul
      (cf31OriginalChart_continuousDet31.comp_continuousOn
        (ht.continuousOn_fderiv_of_isOpen hO le_rfl))
  have hcl : y ∈ closure (O ∩ cf31A8CornerStrict C) :=
    cf31A8CornerSector_openPart_subset_closureStrict31 C O hO hy
  have hg' : ContinuousAt g y := hg.continuousAt (hO.mem_nhds hy.1)
  have hnonneg : 0 ≤ g y := by
    by_contra! hn
    have hp : {x | g x ∈ Set.Iio (0 : ℝ)} ∈ 𝓝 y :=
      hg' (isOpen_Iio.mem_nhds hn)
    obtain ⟨N, hsub, hopen, hyN⟩ := mem_nhds_iff.mp hp
    obtain ⟨z, hzN, hz⟩ := mem_closure_iff.mp hcl N hopen hyN
    have hnz : g z < 0 := hsub hzN
    exact (not_lt_of_ge (hs z hz).le) hnz
  have hne : g y ≠ 0 := mul_ne_zero hsign
    (cf31OriginalA8_cornerTransitionDet_ne31 C O P hO hP t u ht hu hmap hi y hy)
  exact lt_of_le_of_ne hnonneg hne.symm

#print axioms cf31OriginalA8_cornerTransitionSignedDet_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
