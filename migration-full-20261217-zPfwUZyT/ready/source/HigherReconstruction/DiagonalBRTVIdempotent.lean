import HigherReconstruction.DiagonalBRTVConverge
import HigherReconstruction.DiagonalBRTVSandwich
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

theorem strictRep [Fintype I] {F : R k I} (hF : constantCoeff F = 0)
    {W : Probe (R k I) (curvature F)} {x : zeroEnd W}
    (hx : x ∈ cycles W) (g : Related (x*x) x) :
    ∃ q : zeroEnd W, q ∈ cycles W ∧ q*q=q ∧ Related q x := by
  obtain ⟨a⟩ := Fibre.corrected hF W
  let H := shield a
  let y := H.q*x*H.q
  have hy : y ∈ cycles W := (cycles W).mul_mem ((cycles W).mul_mem H.closed hx) H.closed
  have h : Related y x := H.fixed hx
  have rel : Related (y*y) y := ((h.mul h hx hy).trans g).trans h.symm
  obtain ⟨t,ht⟩ := rel
  obtain ⟨q,hq,e,b⟩ := strict hy t ht (H.defect hx g)
  exact ⟨q,hq,e,(show Related q y from b).trans h⟩

#print axioms strictRep
end HigherReconstruction.PointRecovery.Projector
end
