import HigherReconstruction.OddRoofMC
import HigherReconstruction.ContactBarExponential

/-! A strictly unital Taylor map fixes the isolated unit word and
preserves the submodule of longer degenerate words. Its binomial powers
obey both conditions, while its local logarithm kills the isolated
unit. This uses the explicit Strict witness, not just triangularity. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 900000

namespace Gauge
open HigherReconstruction.ContactFormal.BarLog
open scoped TensorProduct
variable {u : A} {c : Co k A} {e : A → ℕ} {L : ℕ}
abbrev deviation (c : Co k A) : Module.End k (Words k A) := expand c - 1

theorem step_deg (h : Strict u u c) {x : Words k A} (hx : x ∈ Degenerate k u) :
    deviation c x ∈ Degenerate k u :=
  Submodule.sub_mem _ (expand_preserves_degenerate c h.higher h.unit hx) hx

theorem step_one (h : Strict u u c) : deviation c (word [u]) = 0 := by
  rw [deviation,LinearMap.sub_apply,Module.End.one_apply,expand_singleton,h.unit,
    letter_single,one_smul,sub_self]

theorem step_empty (c : Co k A) : deviation c (word []) = 0 := by
  rw [deviation,LinearMap.sub_apply,Module.End.one_apply,expand_empty,word_nil,sub_self]

theorem step_grade (h : Graded g g c) {x : Words k A} (hx : x ∈ Homogeneous k g p) :
    deviation c x ∈ Homogeneous k g p := by
  refine Submodule.sub_mem _ ?_ hx
  apply map_mem_of_single
  intro w hw
  have t : degree g (FreeMonoid.toList w) = p := (Finsupp.mem_supported k x).mp hx hw
  rw [← t]
  exact expand_word_grade c g g h _

variable {V : Type*} [AddCommGroup V] [Module k V]
    {N : Module.End k V} {S : Submodule k V} {x : V}

theorem power_stable (h : ∀ {x : V}, x ∈ S → N x ∈ S) (hx : x ∈ S) (n : ℕ) :
    (N^n) x ∈ S := by
  induction n with
  | zero => rwa [pow_zero,Module.End.one_apply]
  | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact h ih

theorem power_kill (h : N x = 0) (n : ℕ) : (N^(n+1)) x = 0 := by
  rw [pow_succ,Module.End.mul_apply,h,map_zero]

variable [CharZero k]

omit [CharZero k] in
theorem path_stable (h : ∀ {x : V}, x ∈ S → N x ∈ S) (hx : x ∈ S) (q : ℕ) (t : k) :
    pathAt N q t x ∈ S := by
  rw [pathAt,LinearMap.sum_apply]
  exact S.sum_mem fun i _ => S.smul_mem _ (power_stable h hx i)

omit [CharZero k] in
theorem path_fixes (h : N x = 0) (q : ℕ) (t : k) : pathAt N q t x = x := by
  rw [pathAt,LinearMap.sum_apply,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [HigherReconstruction.ContactFormal.BarLog.binomial,falling]
  · rintro (_|i) _ hne
    · exact False.elim (hne rfl)
    rw [LinearMap.smul_apply,power_kill h,smul_zero]

theorem log_stable (nil : LocallyNilpotent N) (h : ∀ {x : V}, x ∈ S → N x ∈ S)
    (hx : N x ∈ S) : logarithm N nil x ∈ S := by
  rw [logarithm_eq N nil x _ le_rfl,log_explicit,LinearMap.sum_apply]
  refine S.sum_mem fun i _ => ?_
  rw [LinearMap.smul_apply,pow_succ,Module.End.mul_apply]
  exact S.smul_mem _ (power_stable h hx i)

theorem log_kill (nil : LocallyNilpotent N) (hx : N x = 0) : logarithm N nil x = 0 := by
  rw [logarithm_eq N nil x _ le_rfl,log_explicit,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply,power_kill hx,smul_zero]

omit [CharZero k] in
theorem core_deg {x : Words k A} (hx : x ∈ Degenerate k u) : corestrict x = 0 :=
  corestrict_atLeast_two (supported_imp hx fun _ h => h.2)

omit [CharZero k] in
theorem path_strict (h : Strict u u c) (q : ℕ) (t : k) :
    Strict u u (Characteristic.read (pathAt (deviation c) q t)) where
  unit := by rw [Characteristic.read,path_fixes (step_one h),corestrict_word]
  higher w hu hw := core_deg (path_stable (step_deg h) (supported_word ⟨hu,hw⟩) q t)

theorem log_normal (h : Strict u u c) (nil : LocallyNilpotent (deviation c)) :
    norm u (Characteristic.read (logarithm (deviation c) nil)) := by
  intro w hw
  by_cases hl : 2 ≤ w.length
  · exact core_deg (log_stable nil (step_deg h) (step_deg h (supported_word ⟨hw,hl⟩)))
  · have hpos := List.length_pos_of_mem hw
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length=1 by omega)
    have t : u = a := List.mem_singleton.mp hw
    subst a
    rw [Characteristic.read,log_kill nil (step_one h),map_zero]

theorem log_grade (h : Graded g g c) (nil : LocallyNilpotent (deviation c)) (w : List A) :
    logarithm (deviation c) nil (word w) ∈ Homogeneous k g (degree g w) :=
  log_stable nil (step_grade h) (step_grade h (word_grade g w))

#print axioms step_grade
#print axioms path_strict
#print axioms log_normal
#print axioms log_grade
end Gauge
end HigherReconstruction.OddRoof.Taylor
