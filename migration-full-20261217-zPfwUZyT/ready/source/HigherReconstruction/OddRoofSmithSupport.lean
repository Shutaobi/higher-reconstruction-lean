import HigherReconstruction.OddRoofDiscPotential
/-! Pullback along the actual finite exterior matrix preserves both the
parity and the stronger strict degree drop in high arities. Tracing a
nonzero coefficient to a supported summand does not require claiming that
every potential summand survives cancellation. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))


section Detect
omit [CharZero k]
variable {A B : Type*}

theorem letter_origin (u : Letters k A →ₗ[k] Letters k B) (x : Letters k A) (b : B)
    (h : b ∈ (u x).support) :
    ∃ a ∈ x.support, b ∈ (u (Finsupp.single a 1)).support := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp h
  conv_lhs => rw [← Finsupp.sum_single x,map_finsuppSum,Finsupp.sum,Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero ?_
  intro a ha
  have e : u (Finsupp.single a 1) b = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr (hn a ha))
  rw [show Finsupp.single a (x a) = x a • Finsupp.single a (1:k) by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,Finsupp.smul_apply,e,smul_zero]

theorem word_origin (m : List A → Letters k B) (x : Words k A) (b : B)
    (Q : List A → Prop) (hx : x ∈ Supported k Q)
    (h : b ∈ (taylor m x).support) :
    ∃ v : List A, Q v ∧ b ∈ (m v).support := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp h
  refine linear_kill ((Finsupp.lapply b).comp (taylor m)) ?_ hx
  intro v hv
  have e : m v b = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr (hn v hv))
  rw [LinearMap.comp_apply,Finsupp.lapply_apply,taylor_word]
  cases v with
  | nil => rfl
  | cons => exact e

end Detect

variable (P : Palette k I) (R : Palette k J) (Y : Graph.Network R)
theorem pulled_support (m : List R.S → Letters k R.S) (w : List P.S) (a : P.S)
    (ha : a ∈ (Unary.Taylor.transfer (finiteLinear L P R) m w).support) :
    ∃ (b : R.S) (v : List R.S), P.g a = R.g b ∧ v.length = w.length ∧
      degree R.g v = degree P.g w ∧ b ∈ (m v).support := by
  let D := (finiteLinear L P R).toLinearMap
  let x := diagonal D (word w)
  have hl : x ∈ Supported k (fun v => v.length = w.length) := by
    unfold x
    rw [diagonal_word]
    exact product_length (fun a => D (Finsupp.single a 1)) w
  have hg : x ∈ Homogeneous k R.g (degree P.g w) := finite_word L P R w
  have both : x ∈ Supported k (fun v => v.length = w.length ∧ degree R.g v = degree P.g w) :=
    (Finsupp.mem_supported k _).mpr fun z hz =>
      ⟨(Finsupp.mem_supported k x).mp hl hz,(Finsupp.mem_supported k x).mp hg hz⟩
  obtain ⟨b,hb,ab⟩ := letter_origin (finiteLinear L P R).symm.toLinearMap (taylor m x) a ha
  obtain ⟨v,⟨len,deg⟩,hv⟩ := word_origin m x b _ both hb
  exact ⟨b,v,finite_degree L.symm R P b a ab,len,deg,hv⟩

theorem transformed_grade : Parity P.g P.g 1 (transformed L P R Y) := by
  intro w a ha
  obtain ⟨b,v,ab,_,deg,hv⟩ := pulled_support L P R (changed (evenScalar L)⁻¹ Y).m w a ha
  rw [ab,← deg]
  exact (changed (evenScalar L)⁻¹ Y).grade v b hv

theorem transformed_lower (w : List P.S) (n : 3 ≤ w.length) (a : P.S)
    (ha : a ∈ (transformed L P R Y w).support) :
    P.g a ≤ degree P.g w - 1 := by
  obtain ⟨b,v,ab,len,deg,hv⟩ := pulled_support L P R (changed (evenScalar L)⁻¹ Y).m w a ha
  rw [Graph.Network.higher _ (show 3 ≤ v.length by omega)] at hv
  rw [ab,← deg]
  exact (Graph.properties hv).2.2

#print axioms letter_origin
#print axioms word_origin
#print axioms pulled_support
#print axioms transformed_grade
#print axioms transformed_lower
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
