import HigherReconstruction.HHBarCharGaugeTransfer
import HigherReconstruction.HHBarCharGaugeSeries

/-! Exact signed Taylor terms; the comparison is on whole cochains
up to Hochschild boundaries, then read on the empty tensor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

open Ordered (insert exacts insert_add insert_zero)
variable {F H : Op k A} {P Q : Module.End k (Co k A)}

open Valid
namespace Transfers
variable {W : Prism.Odd D} (h : Valid D W.x H) (E : StrictUnit D)
    (r : Transfers D W.x H p P)


theorem eval_neg (D : RawDG k g) (n : ℤ) (f : Co k A) (v : V k A) (hv : v ∈ AtLeast k A 2) :
    evaluate D n (-f) v = -evaluate D n f v := by
  rw [eq_neg_iff_add_eq_zero,←eval_add _ _ _ _ _ hv,neg_add_cancel,eval_zero _ _ _ hv]

include r
theorem successor (z : D.bar.cycles p) :
    ∃ u : D.bar.cycles p, D.bar.cls p u = D.bar.ad W.cycle p (D.bar.cls p z) ∧
      symbol u = -P (symbol z) := by
  obtain ⟨a,ha,e⟩ := r.compare z
  change symbol a = P (symbol z) - insert g 0 W.x (symbol z) at e
  refine ⟨D.bar.chainAd W.cycle p z - a,?_,?_⟩
  · rw [AlgebraBar.ad_mk]
    erw [map_sub (D.bar.cls p) (D.bar.chainAd W.cycle p z) a]
    rw [(D.bar.cls_zero a).mpr ha,sub_zero]
  · have hs (u v : D.bar.cycles p) : symbol (u-v) = symbol u - symbol v := by
      apply LinearMap.ext
      intro w
      exact map_sub corestrict (u.val w) (v.val w)
    rw [hs,Ordered.chainAd_symbol,e]
    abel

include h
theorem powers (z : D.bar.cycles p) (n : ℕ) :
    ∃ u : D.bar.cycles p, D.bar.cls p u = (⇑(D.bar.ad W.cycle p))^[n] (D.bar.cls p z) ∧
      symbol u 1 = (-1:k)^n • coeval z (term E H n) := by
  induction n generalizing z with
  | zero =>
    refine ⟨z,rfl,?_⟩
    rw [pow_zero,one_smul,zero_term,coeval_on_unit]
  | succ n ih =>
    obtain ⟨u,hu,eu⟩ := r.successor z
    obtain ⟨v,hv,ev⟩ := ih u
    refine ⟨v,?_,?_⟩
    · rw [hv,hu,Function.iterate_succ_apply]
    rw [ev,succ_term,coeval,coeval,r.eval _ _ (h.level_term E n).1,eu,
      eval_neg _ _ _ _ (h.level_term E n).1,pow_succ,mul_smul,neg_one_smul]

theorem scaled_power (z : D.bar.cycles p) (t : k) (n : ℕ) :
    ∃ u : D.bar.cycles p,
      D.bar.cls p u = (t^n/(n.factorial:k)) • (⇑(D.bar.ad W.cycle p))^[n] (D.bar.cls p z) ∧
      symbol u 1 = coeval z (scaled E H t n) := by
  obtain ⟨u,hu,e⟩ := powers h E r z n
  refine ⟨(t^n/(n.factorial:k)) • u,by rw [map_smul,hu],?_⟩
  change corestrict ((t^n/(n.factorial:k)) • u.val 1) = _
  rw [map_smul,show corestrict (u.val 1) = _ from e,smul_smul,scaled,map_smul,
    div_mul_eq_mul_div,← mul_pow,mul_neg_one]

#print axioms successor
#print axioms powers
#print axioms scaled_power
end Transfers
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
