import HigherReconstruction.DiagonalBRTVGauge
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

theorem degree (a : zeroEnd U) {v : U.space} (h : v ∈ U.obj.part n) :
    a.val v ∈ U.obj.part n := by
  have t := a.property n v h
  rwa [add_zero] at t

theorem weight {v : U.space} (h : v ∈ U.obj.part n) (i : U.frame.idx) :
    Mono (n+U.frame.w i) (U.frame.b.repr v i) :=
  (le_of_eq (U.frame.grade n) h) i

theorem hom_smul {v : U.space} {a : S} (h : v ∈ U.obj.part n)
    (t : Mono m a) (e : m+n=r) : a • v ∈ U.obj.part r := by
  rw [U.frame.grade]
  intro i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,← e,add_assoc]
  exact t.mul (weight h i)

theorem basis_degree (U : Probe (R k I) p) (i : U.frame.idx) :
    U.frame.b i ∈ U.obj.part (-U.frame.w i) := by
  rw [U.frame.grade]
  exact basis_mem _ _ _

theorem unit_mono {z : S} (h : Mono n z) (e : Fibre.atOne k I z ≠ 0) :
    ∃ c : S, Mono (-n) c ∧ c*z = 1 := by
  have hn : 2*(n/2)=n := by
    by_contra t
    exact e (by rw [h.odd_zero t,map_zero])
  rw [h.pack,Fibre.at_one] at e
  obtain ⟨b,hb⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr e)
  refine ⟨AddMonoidAlgebra.single (-(n/2)) (↑b⁻¹ : R k I),
    Mono.single _ _ (by omega),?_⟩
  rw [h.pack,← hb,AddMonoidAlgebra.single_mul_single,neg_add_cancel,Units.inv_mul]
  rfl

/-- A certificate for removing a nonzero column of a homogeneous
projector. The covector already factors through the projector. -/
structure Column (x : zeroEnd U) where
  j : U.frame.idx
  f : U.space →ₗ[S] S
  grade : ∀ n v, v ∈ U.obj.part n → Mono (n+U.frame.w j) (f v)
  through : ∀ v, f (x.val v) = f v
  one : f (x.val (U.frame.b j)) = 1

#print axioms degree
#print axioms hom_smul
#print axioms unit_mono
end HigherReconstruction.PointRecovery.Projector
end
