import HigherReconstruction.DiagonalBRTVColumn
import HigherReconstruction.DiagonalBRTVIdempotent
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

variable {x : zeroEnd U}
local notation "S" => Periodic (R k I)

theorem idem_apply (g : x*x=x) (v : U.space) : x.val (x.val v) = x.val v :=
  congrArg (fun f : zeroEnd U => f.val v) g

variable [Fintype I]

theorem vanishes (g : x*x=x) (h : read x = 0) : x = 0 := by
  letI : IsAdicComplete (maxCoord k I) (zeroEnd U) :=
    complete ((homBasis U.frame U.frame).basis 0)
  have a : x ∈ Newton.filtration (maxCoord k I) (zeroEnd U) 1 := by
    rw [Newton.filtration,pow_one]
    exact Fibre.origin_of_read x h
  apply IsHausdorff.haus' (I:=maxCoord k I)
  intro n
  rw [SModEq.sub_mem,sub_zero]
  induction n with
  | zero => exact Newton.all _ _
  | succ n ih =>
    have z := Newton.product ih a
    rwa [g] at z

theorem pivot (g : x*x=x) (ne : x ≠ 0) : Nonempty (Column x) := by
  classical
  obtain ⟨i,j,h⟩ : ∃ i j, read x i j ≠ 0 := by
    by_contra! t
    exact ne (vanishes g (Matrix.ext t))
  have w := weight (degree x (basis_degree U j)) i
  obtain ⟨c,hc,he⟩ := unit_mono w h
  let f := c • ((U.frame.b.coord i).comp x.val)
  have hf (v : U.space) : f v = c * (U.frame.b.repr (x.val v) i) := rfl
  have ht (v : U.space) : f (x.val v) = f v := by rw [hf,hf,idem_apply g]
  refine ⟨⟨j,f,?_,ht,?_⟩⟩
  · intro n v hv
    rw [hf,show n+U.frame.w j = -(-U.frame.w j+U.frame.w i)+(n+U.frame.w i) by omega]
    exact hc.mul (weight (degree x hv) i)
  · rw [ht,hf]
    exact he

#print axioms vanishes
#print axioms pivot
end HigherReconstruction.PointRecovery.Projector
end
