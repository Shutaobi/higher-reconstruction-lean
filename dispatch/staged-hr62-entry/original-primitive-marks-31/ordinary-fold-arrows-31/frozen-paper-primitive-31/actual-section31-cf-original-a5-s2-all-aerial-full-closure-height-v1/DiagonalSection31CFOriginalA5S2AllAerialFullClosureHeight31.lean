import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullNormalRecover31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Mathlib.Topology.Order.OrderClosed

/-! The original full retained upper point has nonnegative height on
the same ordered ARRTW closure. This sign is inherited from the
actual doubled open normalization. No extra condition on boundary
points and no atlas or range-openness claim is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open Topology
open scoped BigOperators

variable {b m : ℕ}

theorem cf31A5AllAerialFullFirstHeight_nonnegOnClosure31
    (w : CF31ARRTWEllipsoidProduct31 b m) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b m) :
    0 ≤ ((w (cf31A5AllAerialFullRetained31 b m)).val (cf31A5AllAerialFullFirst31 b m)).2 := by
  let S := cf31A5AllAerialFullRetained31 b m
  let f (w : CF31ARRTWEllipsoidProduct31 b m) := ((w S).val (cf31A5AllAerialFullFirst31 b m)).2
  let P : Set (CF31ARRTWEllipsoidProduct31 b m) := {w | 0 ≤ f w}
  have valCont : Continuous (fun w : CF31ARRTWEllipsoid (↥S.val) => w.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have hf : Continuous f :=
    ((continuous_apply (cf31A5AllAerialFullFirst31 b m)).comp
      (valCont.comp (continuous_apply S))).snd
  have hP : IsClosed P := isClosed_le continuous_const hf
  have hbase : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m)) ⊆ P := by
    rintro _ ⟨U,rfl⟩
    change 0 ≤ ((cf31ARRTWOpenEllipsoid31 U S).val (cf31A5AllAerialFullFirst31 b m)).2
    rw [cf31ARRTWOpenEllipsoid_at31]
    let v := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
    have hR : 0 < cf31ARRTWClusterRadius31 S.val v :=
      cf31ARRTWClusterRadius_pos31 S.val S.property v (cf31DoubleOpenPoint_injective (cf31ARRTWOpenCentred U))
    have ha₂ : (cf31ARRTWClusterCenter31 S.val v).2 = 0 := by
      change (∑ p : CFDoubleLabels31 b m, (v p).2) /
        ((Finset.univ : Finset (CFDoubleLabels31 b m)).card : ℝ) = 0
      have hz : (∑ p : CFDoubleLabels31 b m, (v p).2) = 0 :=
        (cf31ARRTWOpenCentred_moments31 U).2.1
      rw [hz,zero_div]
    change 0 ≤ (cf31ARRTWClusterRadius31 S.val v)⁻¹*((v (.inl 0)).2-(cf31ARRTWClusterCenter31 S.val v).2)
    rw [ha₂,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hR.le) ((cf31ARRTWOpenCentred U).positive 0).le
  exact closure_minimal hbase hP hw

#print axioms cf31A5AllAerialFullFirstHeight_nonnegOnClosure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
