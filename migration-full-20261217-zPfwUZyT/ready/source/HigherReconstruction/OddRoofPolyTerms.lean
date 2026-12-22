import HigherReconstruction.OddRoofPolyDerivative
/-! Trace a nonzero coefficient of one actual Schouten summand back to
nonzero entries of the inputs. Signs are kept; the argument only
forgets a sign after proving that its term is nonzero. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

open HigherReconstruction.FormalSeriesPartial

def pick (r : ℤ) (e : I →₀ ℕ) : La k I →ₗ[k] k :=
  (MvPowerSeries.coeff e).comp (Finsupp.lapply r)

theorem pick_single {r t : ℤ} {e : I →₀ ℕ} {x : MvPowerSeries I k}
    (h : pick r e (mon t x) ≠ 0) : r = t ∧ coeff e x ≠ 0 := by
  change coeff e ((Finsupp.single t x) r) ≠ 0 at h
  by_cases hr : r = t
  · subst r
    rw [Finsupp.single_eq_same] at h
    exact ⟨rfl,h⟩
  rw [Finsupp.single_eq_of_ne hr,map_zero] at h
  exact (h rfl).elim

variable [DecidableEq I] {p q : Poly k I} {d b : ℤ}

theorem pick_product {r t u : ℤ} {e : I →₀ ℕ} {m n : ℕ} {x y : MvPowerSeries I k}
    (h : pick r e (((-1 : La k I)^m * mon t x) * ((-1 : La k I)^n * mon u y)) ≠ 0) :
    r = t+u ∧ ∃ g f, g+f=e ∧ coeff g x ≠ 0 ∧ coeff f y ≠ 0 := by
  rw [sign_mon,sign_mon] at h
  rw [mon,mon,AddMonoidAlgebra.single_mul_single] at h
  obtain ⟨rfl',ht⟩ := pick_single h
  obtain ⟨g,f,hgf,hg,hf⟩ := nonzero_pair _ _ _ ht
  rw [sign_coeff] at hg hf
  exact ⟨rfl',g,f,hgf,right_ne_zero_of_mul hg,right_ne_zero_of_mul hf⟩

def term (z : Labels I) (p q : Poly k I) (i : Option I) (a t : Finset (Option I)) : La k I :=
  (-1 : La k I)^cross (order z) a t * applyCoordinate i (p a) * contract (order z) i q t

theorem term_support (hp : Grade d p) (hq : Grade b q) {z : Labels I} {i : Option I}
    {a t : Finset (Option I)} {r : ℤ} {e : I →₀ ℕ} (h : pick r e (term z p q i a t) ≠ 0) :
    i ∉ t ∧ ∃ u v : ℤ, r=u+v ∧ ∃ g f, g+f=e ∧
      coeff (g+bumpOf i) ((p a) u) ≠ 0 ∧ coeff f ((q (insert i t)) v) ≠ 0 := by
  rw [term,contract] at h
  by_cases hi : i ∈ t
  · rw [if_pos hi,mul_zero,map_zero] at h
    exact (h rfl).elim
  rw [if_neg hi,hp.mono a,hq.mono (insert i t),derivative_mon] at h
  obtain ⟨hr,g,f,hgf,hg,hf⟩ := pick_product h
  exact ⟨hi,_,_,hr,g,f,hgf,derivative_nonzero _ _ _ _ hg,hf⟩

variable [Fintype I]

theorem half_term (z : Labels I) {j : Key I} (h : entry j (half z p q) ≠ 0) :
    ∃ i, ∃ a ⊆ j.s, pick j.r j.e (term z p q i a (j.s \ a)) ≠ 0 := by
  change pick j.r j.e (half z p q j.s) ≠ 0 at h
  rw [half,map_sum] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [wedge,map_sum] at hi
  obtain ⟨a,ha,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨i,a,mem_powerset.mp ha,ht⟩

#print axioms pick_single
#print axioms pick_product
#print axioms term_support
#print axioms half_term
end HigherReconstruction.OddRoof.DiscChart.Weight
