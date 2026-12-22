import HigherReconstruction.D5Log
import HigherReconstruction.D5Derivation

/-!
# A tangent contact operator on the genuine 22-jet

The hypothesis is the elementary contact identity and a strict
increase of the filtration by g−1. Nilpotence, the logarithm identity,
the chain rule on H, and scalar separation are conclusions.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Log
open HigherReconstruction.D5Log.Contact
open MvPowerSeries (C X)
open V

set_option maxHeartbeats 220000
abbrev J (K : Type*) [Field K] := S K ⧸ W (K := K) 23
variable {K : Type*} [Field K]

def π : S K →+* J K := Ideal.Quotient.mk (W (K := K) 23)

theorem π_surj : Function.Surjective (π (K := K)) := Ideal.Quotient.mk_surjective

theorem π_zero (f : S K) : π f = 0 ↔ f ∈ W 23 := Ideal.Quotient.eq_zero_iff_mem

theorem π_eq (f g : S K) : π f = π g ↔ f-g ∈ W 23 := Ideal.Quotient.eq

theorem π_C (k : K) : π (C k) = algebraMap K (J K) k := by
  change Ideal.Quotient.mk (W (K := K) 23) (algebraMap K (S K) k) = _
  exact Ideal.Quotient.mk_algebraMap _ _ _

theorem π_smul (k : K) (f : S K) : k • π f = π (C k * f) := by
  rw [map_mul, π_C]; exact Algebra.smul_def k (π f)

def Tjet : Ideal (J K) := Ideal.map (π (K:=K)) (contactIdeal H)

theorem Tjet_lift {f : S K} (h : π f ∈ Tjet) :
    f ∈ contactIdeal H ⊔ W 23 := by
  obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective π π_surj).mp h
  have hi := Submodule.add_mem_sup ha ((π_eq f a).mp he.symm)
  simpa only [add_sub_cancel, add_sub_cancel_left] using hi

theorem H_mem : π (H : S K) ∈ Tjet := by
  apply Ideal.mem_map_of_mem
  exact Ideal.subset_span (by simp)

theorem relative_mem {D : S K → J K} (h : Relative π D) :
    D H ∈ Tjet := by
  have he : Chain π D H := h.chain_normal 8 equation
  have hx (u : V) : D (X u) * π (deriv u H) ∈ Tjet := by
    apply Ideal.mul_mem_left
    apply Ideal.mem_map_of_mem
    apply Ideal.subset_span
    cases u <;> simp
  rw [he]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (hx t) (hx y)) (hx z)) (hx x)

/-- g is K-linear contact and g−1 strictly raises weight. The condition
on products holds for all products, not just basis monomials. -/
structure Tangent (g : Module.End K (J K)) : Prop where
  unit : IsUnit (g 1)
  prod : ∀ a b, g (a*b) * g 1 = g a * g b
  raises : ∀ (n : ℕ) (f : S K), f ∈ W n →
    ∃ e : S K, e ∈ W (n+1) ∧ π e = g (π f) - π f

namespace Tangent
variable {g : Module.End K (J K)} (h : Tangent g)
include h

theorem iterate (j : ℕ) (a : J K) :
    ∃ f : S K, f ∈ W j ∧ π f = ((g-1)^j) a := by
  induction j with
  | zero =>
    obtain ⟨f,hf⟩ := π_surj a
    exact ⟨f, by intro i hi; omega, by simpa using hf⟩
  | succ j ih =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨e,hm,hh⟩ := h.raises j f hf
    exact ⟨e,hm,by rw [hh, he, pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply]⟩

theorem nil : (g-1)^23 = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨f,hf,he⟩ := h.iterate 23 a
  rw [← he]
  exact (π_zero f).mpr hf

theorem contact : Contact g 23 := ⟨h.unit,h.prod,h.nil⟩

theorem fix22 {a : S K} (ha : a ∈ W 22) : g (π a) = π a := by
  obtain ⟨e,he,hh⟩ := h.raises _ _ ha
  exact sub_eq_zero.mp (hh.symm.trans ((π_zero e).mpr he))

variable [CharZero K]

theorem relative : Relative π (fun f : S K => D g 23 (π f)) where
  add := by intro a b; rw [map_add, h.contact.D_add]
  mul := by intro a b; rw [map_mul, h.contact.D_mul]
  const := by intro a; rw [π_C, h.contact.D_algebraMap]

theorem logH : logOp g 23 (π H) ∈ Tjet := by
  have hr : logOp g 23 (π H) - π H * logOp g 23 1 ∈ Tjet := relative_mem h.relative
  simpa using Ideal.add_mem _ hr (Ideal.mul_mem_right (logOp g 23 1) _ H_mem)


theorem normalize_log {a b : J K} {c c' : K}
    (he : g (a + c • b) = a + c' • b) (hk : g b = b) :
    logOp g 23 a = (c'-c) • b := by
  rw [map_add, map_smul, hk] at he
  have ha : g a = a + (c'-c) • b := by
    rw [sub_smul, ← add_sub_assoc]
    exact eq_sub_of_add_eq he
  have hb : g ((c'-c) • b) = (c'-c) • b := by rw [map_smul, hk]
  exact h.contact.log_affine ha hb

theorem normalized {c c' : K}
    (he : g (π H + c • π residual) = π H + c' • π residual) :
    c = c' := by
  have hu := h.normalize_log he (h.fix22 (a := residual) residual_weight)
  have hm : (c'-c) • π (residual : S K) ∈ Tjet := by rw [← hu]; exact h.logH
  rw [π_smul] at hm
  exact parameters_equal (Tjet_lift hm)

end Tangent
end HigherReconstruction.D5Contact.Formal

