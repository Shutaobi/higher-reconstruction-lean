import HigherReconstruction.PeifferResidue
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # Finite over k[[t]] from finite closed fibre and separation

Construct the series coefficients recursively in the formal power series
ring. No completeness of the target module is needed once it has an
O-action and is separated, since the source series already converge.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
universe u v
variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M]
  [Module (O k) M] [IsScalarTower k (O k) M]



def atX (k M : Type u) [Field k] [AddCommGroup M] [Module k M]
    [Module (O k) M] [IsScalarTower k (O k) M] : Submodule k M :=
  (LinearMap.range (LinearMap.lsmul (O k) M X)).restrictScalars k

def Separated (k M : Type u) [Field k] [AddCommGroup M] [Module (O k) M] : Prop :=
  ∀ x : M, (∀ n : ℕ, ∃ y : M, x = (X : O k)^n • y) → x = 0

omit [Module k M] [IsScalarTower k (O k) M] in
theorem separated_of_base {T : Type u} [CommRing T] [Module T M] (I : Ideal T)
    [IsHausdorff I M] (t : T) (mem : t ∈ I) (act : ∀ x : M, (X : O k) • x = t • x) :
    Separated k M := by
  intro x h
  apply IsHausdorff.haus' (I:=I)
  intro n
  obtain ⟨y,e⟩ := h n
  have pow (m : ℕ) : (X : O k)^m • y = t^m • y := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul,one_smul]
    | succ m ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,ih,act]
  rw [SModEq.sub_mem,sub_zero,e,pow]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow mem n) Submodule.mem_top

variable {ι : Type v} [Fintype ι]

structure Rec (k M : Type u) (ι : Type v) [Field k] [AddCommGroup M] [Module k M]
    [Module (O k) M] [Fintype ι] where
  gen : ι → M
  step : M → M
  digit : M → ι → k
  split : ∀ x : M, x = (∑ i, digit x i • gen i) + (X : O k) • step x

namespace Rec
variable (d : Rec k M ι)

def series (x : M) (i : ι) : O k :=
  PowerSeries.mk (fun n => d.digit (d.step^[n] x) i)

omit [IsScalarTower k (O k) M] in
theorem series_step (x : M) (i : ι) :
    d.series x i = C (d.digit x i) + X * d.series (d.step x) i := by
  have h : tail (d.series x i) = d.series (d.step x) i := by
    apply PowerSeries.ext
    intro n
    simp only [series,tail,coeff_mk,Function.iterate_succ_apply]
  rw [split_series (d.series x i),h,mul_comm]
  simp [series]

def combine : (ι → O k) →ₗ[O k] M where
  toFun f := ∑ i, f i • d.gen i
  map_add' f g := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul,RingHom.id_apply,Finset.smul_sum]

theorem combine_step (x : M) :
    d.combine (d.series x) = (∑ i, d.digit x i • d.gen i) +
      (X : O k) • d.combine (d.series (d.step x)) := by
  change (∑ i, d.series x i • d.gen i) = _ + (X : O k) • ∑ i, d.series (d.step x) i • d.gen i
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [d.series_step,add_smul,mul_smul,← PowerSeries.algebraMap_eq,IsScalarTower.algebraMap_smul]

def error (x : M) : M := x - d.combine (d.series x)

theorem error_step (x : M) : d.error x = (X : O k) • d.error (d.step x) := by
  rw [error,d.combine_step,error,smul_sub]
  conv_lhs => lhs; rw [d.split x]
  rw [add_sub_add_left_eq_sub]

theorem onto (sep : Separated k M) : Function.Surjective d.combine := by
  intro x
  refine ⟨d.series x, (sub_eq_zero.mp (sep (d.error x) ?_)).symm⟩
  intro n
  induction n generalizing x with
  | zero => exact ⟨d.error x,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (d.step x)
    exact ⟨z,by rw [d.error_step,hz,pow_succ',mul_smul]⟩


theorem expanded (f : ι → O k) :
    d.combine f = (∑ i, coeff 0 (f i) • d.gen i) +
      (X : O k) • d.combine (fun i => tail (f i)) := by
  change (∑ i, f i • d.gen i) = _ + (X : O k) • ∑ i, tail (f i) • d.gen i
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => lhs; rw [split_series (f i)]
  rw [add_smul,mul_comm (tail (f i)),mul_smul,← PowerSeries.algebraMap_eq,
    IsScalarTower.algebraMap_smul]

theorem zero_head (b : Module.Basis ι k (M ⧸ atX k M))
    (lift : ∀ i, (atX k M).mkQ (d.gen i) = b i)
    (f : ι → O k) (h : d.combine f = 0) : ∀ i, coeff 0 (f i) = 0 := by
  let v := d.combine (fun i => tail (f i))
  have hx : (X : O k) • v ∈ atX k M := ⟨v,rfl⟩
  have he : (atX k M).mkQ ((X : O k) • v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  have e := congrArg (atX k M).mkQ h
  rw [d.expanded,map_add,he,add_zero,map_zero,map_sum] at e
  simp only [map_smul,lift] at e
  exact (Fintype.linearIndependent_iff.mp b.linearIndependent) _ e

theorem mono (b : Module.Basis ι k (M ⧸ atX k M))
    (lift : ∀ i, (atX k M).mkQ (d.gen i) = b i)
    (reg : ∀ x : M, (X : O k) • x = 0 → x = 0) : Function.Injective d.combine := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have test (n : ℕ) (g : ι → O k) (h : d.combine g = 0) : ∀ i, coeff n (g i) = 0 := by
    induction n generalizing g with
    | zero => exact d.zero_head b lift g h
    | succ n ih =>
      have head := d.zero_head b lift g h
      rw [d.expanded] at h
      simp only [head,zero_smul,Finset.sum_const_zero,zero_add] at h
      intro i
      have hi := ih _ (reg _ h) i
      simpa only [tail,coeff_mk] using hi
  funext i
  apply PowerSeries.ext
  intro n
  rw [test n f hf i]
  exact (map_zero (coeff n)).symm

end Rec

theorem exists_lift (b : Module.Basis ι k (M ⧸ atX k M)) :
    ∃ d : Rec k M ι, ∀ i, (atX k M).mkQ (d.gen i) = b i := by
  classical
  let π := (atX k M).mkQ
  choose g hg using (fun i => (atX k M).mkQ_surjective (b i))
  let digits (x : M) (i : ι) := b.repr (π x) i
  have h (x : M) : x - ∑ i, digits x i • g i ∈ atX k M := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change π (x - ∑ i, digits x i • g i) = 0
    rw [map_sub,map_sum,sub_eq_zero]
    calc
      π x = ∑ i, digits x i • b i := (b.sum_repr (π x)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        exact congrArg (fun z => digits x i • z) (hg i).symm
  have step (x : M) : ∃ y, (X : O k) • y = x - ∑ i, digits x i • g i := h x
  choose t ht using step
  exact ⟨⟨g,t,digits, fun x => by rw [ht x,add_sub_cancel]⟩, hg⟩

theorem finite (sep : Separated k M) [Module.Finite k (M ⧸ atX k M)] :
    Module.Finite (O k) M := by
  obtain ⟨d,_⟩ := exists_lift (Module.Free.chooseBasis k (M ⧸ atX k M))
  exact Module.Finite.of_surjective d.combine (d.onto sep)

def freeBasis (sep : Separated k M) (reg : ∀ x : M, (X : O k) • x = 0 → x = 0)
    (b : Module.Basis ι k (M ⧸ atX k M)) : Module.Basis ι (O k) M :=
  let d := Classical.choose (exists_lift b)
  (Pi.basisFun (O k) ι).map (LinearEquiv.ofBijective d.combine
    ⟨d.mono b (Classical.choose_spec (exists_lift b)) reg, d.onto sep⟩)

#print axioms freeBasis
#print axioms finite
#print axioms separated_of_base
end HigherReconstruction.ResidueDual.Series

