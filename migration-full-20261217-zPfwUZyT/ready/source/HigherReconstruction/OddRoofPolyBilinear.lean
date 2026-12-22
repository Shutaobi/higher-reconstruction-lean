import HigherReconstruction.OddRoofPolyPath
/-! k-bilinearity of the actual exterior/Laurent Schouten pair and
the suspended skew signs used in its two MC equations. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] (z : Labels I)

theorem contract_add (i : Option I) (p q : Poly k I) (s : Finset (Option I)) :
    contract (order z) i (p+q) s =
      contract (order z) i p s + contract (order z) i q s := by
  by_cases h : i ∈ s <;> simp [contract,h,mul_add]

theorem contract_scale (i : Option I) (c : k) (p : Poly k I) (s : Finset (Option I)) :
    contract (order z) i (c • p) s = c • contract (order z) i p s := by
  by_cases h : i ∈ s
  · simp [contract,h]
  rw [contract,contract,if_neg h,if_neg h,Pi.smul_apply]
  exact mul_smul_comm _ _ _

variable [Fintype I]

theorem sum_left (p q r : Poly k I) : half z (p+q) r = half z p r + half z q r := by
  funext s
  simp only [half,wedge,Pi.add_apply,map_add,mul_add,add_mul,sum_add_distrib]

theorem sum_right (p q r : Poly k I) : half z p (q+r) = half z p q + half z p r := by
  funext s
  simp only [half,wedge,Pi.add_apply,contract_add,mul_add,sum_add_distrib]

theorem scale_left (c : k) (p q : Poly k I) : half z (c • p) q = c • half z p q := by
  funext s
  simp only [half,wedge,Pi.smul_apply,map_smul,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

theorem scale_right (c : k) (p q : Poly k I) : half z p (c • q) = c • half z p q := by
  funext s
  simp only [half,wedge,Pi.smul_apply,contract_scale,mul_smul_comm,Finset.smul_sum]

def halfL : Poly k I →ₗ[k] Poly k I →ₗ[k] Poly k I where
  toFun p := {
    toFun := half z p
    map_add' := sum_right z p
    map_smul' := fun c q => scale_right z c p q }
  map_add' p q := LinearMap.ext (sum_left z p q)
  map_smul' c p := LinearMap.ext (scale_left z c p)

@[simp] theorem half_apply (p q : Poly k I) : halfL z p q = half z p q := rfl

def eps (k : Type*) [Field k] (d b : ℤ) : k := if d*b % 2 = 0 then 1 else -1

def skewPair {V : Type*} [AddCommGroup V] [Module k V] (h : V →ₗ[k] V →ₗ[k] V)
    (d b : ℤ) : V →ₗ[k] V →ₗ[k] V := h - eps k d b • h.flip

def br (d b : ℤ) : Poly k I →ₗ[k] Poly k I →ₗ[k] Poly k I :=
  skewPair (k:=k) (V:=Poly k I) (halfL (k:=k) z) d b

theorem br_apply (d b : ℤ) (p q : Poly k I) :
    br z d b p q = half z p q - eps k d b • half z q p := rfl

omit [Fintype I] [DecidableEq I] in
theorem eps_skew {V : Type*} [AddCommGroup V] [Module k V] (d b : ℤ) (x y : V) :
    x - eps k d b • y = -(eps k d b • (y - eps k b d • x)) := by
  rw [eps,eps,mul_comm b d]
  split
  · rw [one_smul,one_smul,one_smul,neg_sub]
  rw [neg_one_smul,neg_one_smul,neg_one_smul,neg_neg,sub_neg_eq_add,sub_neg_eq_add,add_comm]

theorem skew (d b : ℤ) (p q : Poly k I) :
    br z d b p q = -(eps k d b • br z b d q p) :=
  eps_skew (k:=k) (V:=Poly k I) d b (half z p q) (half z q p)

theorem mixed (p q : Poly k I) : br z 1 0 p q = schoutenEvenOdd (order z) p q := by
  funext s
  rw [br_apply,show eps k 1 0 = 1 by simp [eps],one_smul,
    Pi.sub_apply,half,half,schoutenEvenOdd,sum_sub_distrib]

theorem curvature (p q : Poly k I) : br z 1 1 p q = half z p q + half z q p := by
  rw [br_apply,show eps k 1 1 = -1 by simp [eps]]
  have h (x : Poly k I) : (-1:k) • x = -x := neg_one_smul k x
  rw [h]
  exact sub_neg_eq_add _ _

#print axioms contract_add
#print axioms contract_scale
#print axioms halfL
#print axioms br_apply
#print axioms skew
#print axioms mixed
#print axioms curvature
end HigherReconstruction.OddRoof.DiscChart.Weight
