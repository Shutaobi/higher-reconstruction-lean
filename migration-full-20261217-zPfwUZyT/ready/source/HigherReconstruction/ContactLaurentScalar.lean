import HigherReconstruction.ContactSeriesEndpoint
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The scalar one-vector bracket on the actual formal/Laurent
coefficient algebra. In particular the u∂u term is evaluated, not
silently discarded by assuming a marked period. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.Series
open Finset Finsupp MvPowerSeries FormalSeriesPartial

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

abbrev La (k J : Type*) [Field k] := AddMonoidAlgebra (S (k:=k) (J:=J)) ℤ

def mon (z : ℤ) (f : S (k:=k) (J:=J)) : La k J := AddMonoidAlgebra.single z f

def dxLaurent (i : J) : La k J →ₗ[k] La k J :=
  Finsupp.lsum k (fun z : ℤ => (Finsupp.lsingle z).comp (coordDeriv (R:=k) i).toLinearMap)

def uEuler : La k J →ₗ[k] La k J :=
  Finsupp.lsum k (fun z : ℤ => (Finsupp.lsingle z).comp (LinearMap.mulLeft k (z : S (k:=k) (J:=J))))

omit [Fintype J] in
@[simp] theorem dx_mon (i : J) (z : ℤ) (f : S (k:=k) (J:=J)) :
    dxLaurent i (mon z f) = mon z (coordDeriv (R:=k) i f) := by
  let L : ℤ → S (k:=k) (J:=J) →ₗ[k] (ℤ →₀ S (k:=k) (J:=J)) :=
    fun q => (Finsupp.lsingle q).comp (coordDeriv (R:=k) i).toLinearMap
  exact Finsupp.lsum_single k L z f

omit [Fintype J] [DecidableEq J] in
@[simp] theorem uEuler_mon (z : ℤ) (f : S (k:=k) (J:=J)) :
    uEuler (mon z f) = mon z ((z : S (k:=k) (J:=J))*f) := by
  let L : ℤ → S (k:=k) (J:=J) →ₗ[k] (ℤ →₀ S (k:=k) (J:=J)) :=
    fun q => (Finsupp.lsingle q).comp (LinearMap.mulLeft k (q : S (k:=k) (J:=J)))
  exact Finsupp.lsum_single k L z f

omit [DecidableEq J] in
theorem mon_sum (z : ℤ) (f : J → S (k:=k) (J:=J)) :
    mon z (∑ i, f i) = ∑ i, mon z (f i) :=
  map_sum (Finsupp.lsingle z : S (k:=k) (J:=J) →ₗ[k] La k J) f Finset.univ

/-- The explicit sum left by the Schouten formula on a scalar and a one-vector.
The last coefficient is b for the paper's convention ξ₁=Σ aᵢθᵢ−bη. -/
def scalarBracket (h : La k J) (a : J → La k J) (b : La k J) : La k J :=
  (∑ i, a i * dxLaurent i h) + b * uEuler h

theorem scalar_bracket (h b : S (k:=k) (J:=J)) (a : J → S (k:=k) (J:=J)) :
    scalarBracket (mon 1 h) (fun i => mon 0 (a i)) (mon 0 b) =
      mon 1 (vector a h + b*h) := by
  rw [scalarBracket, vector_apply]
  simp only [dx_mon,uEuler_mon, Int.cast_one, one_mul]
  simp only [mon,AddMonoidAlgebra.single_mul_single,zero_add]
  change (∑ i, mon 1 (a i * coordDeriv (R:=k) i h)) + mon 1 (b*h) =
    mon 1 ((∑ i, a i * coordDeriv (R:=k) i h) + b*h)
  rw [← mon_sum]
  exact ((Finsupp.lsingle 1 : S (k:=k) (J:=J) →ₗ[k] La k J).map_add _ _).symm

theorem weight_vector (M d : ℕ) (h : 0 < ((M : ℤ)-1)*((d : ℤ)-1)) (hM : 1 < M) :
    2 ≤ d := by
  have : (0 : ℤ) < (M : ℤ) - 1 := by omega
  have q : (0 : ℤ) < (d : ℤ) - 1 := pos_of_mul_pos_right h this.le
  omega

theorem weight_euler (M d : ℕ) (h : 0 < ((M : ℤ)-1)*(d : ℤ)) :
    1 ≤ d := by
  by_contra! h'
  have : d=0 := by omega
  simp [this] at h

#print axioms scalar_bracket
#print axioms weight_vector
end HigherReconstruction.ContactFormal.Series
