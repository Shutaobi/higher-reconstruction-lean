import HigherReconstruction.DiagonalBRTVDifference
import HigherReconstruction.DiagonalBRTVFormula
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

def read (x : zeroEnd U) := Fibre.read (U:=U) (V:=U) (n:=0) x

theorem read_mul (x y : zeroEnd U) : read (x*y) = read x * read y :=
  Fibre.mul (zero_add 0) y x

structure Shield (U : Probe (R k I) p) where
  q : zeroEnd U
  closed : q ∈ cycles U
  related : Related q 1
  left : Fibre.read (differential U) * read q = 0
  right : read q * Fibre.read (differential U) = 0

def shield (a : Fibre.Corrector U) : Shield U where
  q := (show zeroEnd U from a.P) * (show zeroEnd U from a.P)
  closed := (cycles U).mul_mem (show _ ∈ cycles U from a.closed) (show _ ∈ cycles U from a.closed)
  related := ⟨a.H,a.deforms⟩
  left := by
    rw [read_mul,← Matrix.mul_assoc]
    exact (congrArg (fun z => z * Fibre.read a.P) a.left).trans (Matrix.zero_mul _)
  right := by
    rw [read_mul,Matrix.mul_assoc]
    exact (congrArg (fun z => Fibre.read a.P * z) a.right).trans (Matrix.mul_zero _)

namespace Shield
variable [Fintype I] (H : Shield U) {x : zeroEnd U}

theorem squeeze {u v : zeroEnd U} (g : Related u v) :
    (H.q * (u-v) * H.q : zeroEnd U) ∈ origin U U 0 := by
  obtain ⟨t,h⟩ := g
  apply Fibre.origin_of_read
  change read (H.q * (u-v) * H.q) = 0
  rw [read_mul,read_mul,h]
  change read H.q * Fibre.read ((Maps U U).d (-1) t) * read H.q = 0
  rw [Fibre.on_minus_one,mul_add,← Matrix.mul_assoc,H.right,Matrix.zero_mul,zero_add,
    Matrix.mul_assoc,Matrix.mul_assoc,H.left,Matrix.mul_zero,Matrix.mul_zero]

omit [Fintype I] in
theorem fixed (hx : x ∈ cycles U) : Related (H.q * x * H.q) x := by
  have h := (H.related.right hx).mul H.related
    ((cycles U).mul_mem (cycles U).one_mem hx) H.closed
  rwa [one_mul,mul_one] at h

theorem defect (hx : x ∈ cycles U) (g : Related (x*x) x) :
    Newton.err (H.q * x * H.q) ∈ origin U U 0 := by
  have h := H.related.mul H.related (cycles U).one_mem H.closed
  rw [one_mul] at h
  have v := ((h.left hx).right hx)
  rw [mul_one] at v
  have e := H.squeeze (v.trans g)
  have eq : Newton.err (H.q*x*H.q) = H.q * (x * (H.q * H.q) * x - x) * H.q := by
    unfold Newton.err
    simp only [mul_sub,sub_mul,mul_assoc]
  rw [eq]
  exact e

#print axioms squeeze
#print axioms defect
end Shield
end HigherReconstruction.PointRecovery.Projector
end
