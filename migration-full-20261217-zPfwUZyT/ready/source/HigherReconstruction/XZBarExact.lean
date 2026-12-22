import HigherReconstruction.XZBarDual

/-!
# Kernel of restriction on *all* normalized algebraic cochains

For every integer degree, a normalized cocycle with zero shuffle
coordinates admits an actual normalized primitive. In degree zero
the series section is therefore exhaustive modulo boundaries.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]

theorem eval_Lev_zero (t : ℤ) (f : Functional k) {X : ℕ → Outer k} {i : ℤ}
    (hX : ∀ n, Gr outerDeg i (X n)) (hz : ∀ n, applyOuter t f (X n) = 0)
    (r : ℤ) (v : W k) : applyOuter t f (Lev r X v) = 0 := by
  induction v using induction_W with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h',add_zero]
  | smul c _ h => simp only [map_smul,h,smul_zero]
  | base n q => rw [Lev_mon,comb,eval_both _ _ _ _ (hX n),hz,mul_zero]

theorem eval_Aop_zero (t : ℤ) (f : Functional k) (v : Outer k) :
    applyOuter t f (Aop v) = 0 := by rw [Aop_apply,map_sub,eval_sides,sub_self]

theorem eval_J_zero (t : ℤ) {f : Functional k} (hf : readBar f = 0)
    (i : ℤ) (x : P k) : applyOuter t f (J i x) = 0 := by
  have hp (n : ℕ) : applyOuter t f (columnP n) = 0 := by
    rw [columnP,inner_outer]
    simpa [readBar] using congrArg (fun z => coeff n z.1) hf
  have hh (n : ℕ) : applyOuter t f (columnH n) = 0 := by
    rw [columnH,inner_outer]
    simpa [readBar] using congrArg (fun z => coeff n z.2) hf
  rw [J_apply,map_add,map_add,map_add,eval_Lev_zero _ _ gr_columnP hp,
    eval_Lev_zero _ _ gr_columnH hh,
    eval_Lev_zero _ _ gr_AP (fun _ => eval_Aop_zero _ _ _),
    eval_Lev_zero _ _ gr_AH (fun _ => eval_Aop_zero _ _ _)]
  simp

theorem primitive_formula {t : ℤ} {f : Functional k} (hn : Normalized f)
    (hc : barD t f = 0) (hr : readBar f = 0) :
    f = barD (t-1) (sgn k t • primitive t f) := by
  apply word_ext; intro w
  by_cases hw : 0 ∈ w
  · have h : Normalized (sgn k t • primitive t f) := by
      intro v hv;rw [LinearMap.smul_apply,primitive_normalized _ _ _ hv,smul_zero]
    rw [hn w hw,normalized_barD _ h _ hw]
  · have hs := (strong_retract (Clean.basis (k := k) 0 w 0 hw rfl) (gr_unit w)).1
    rw [show elem (k := k) 0 w 0 = unitCell w by rfl] at hs
    have he := congrArg (applyOuter t f) hs
    rw [map_add,map_sub,eval_cycle hc,zero_add,eval_J_zero _ hr,sub_zero,
      eval_cell,diff_cell] at he
    rw [barD_apply,eval_scalar,eval_primitive,N_id (clean_dBar _ hw),he,
      minus_one,neg_neg,← mul_assoc,sgn_square,one_mul]

theorem read_delta (t : ℤ) (f : Functional k) : readBar (barD t f) = 0 := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;>
    simp [readBar,(barD_zero_shuffle _ _ n).1,(barD_zero_shuffle _ _ n).2]

theorem kernel_exact {t : ℤ} {f : Functional k} (hn : Normalized f)
    (hc : barD t f = 0) :
    readBar f = 0 ↔ ∃ g : Functional k, Normalized g ∧ f = barD (t-1) g := by
  constructor
  · intro hr
    refine ⟨sgn k t • primitive t f,?_,primitive_formula hn hc hr⟩
    intro w hw;rw [LinearMap.smul_apply,primitive_normalized _ _ _ hw,smul_zero]
  · rintro ⟨g,_,rfl⟩;exact read_delta _ _

theorem read_sub (f g : Functional k) : readBar (f-g) = readBar f - readBar g := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;> simp [readBar]

theorem normalized_sub {f g : Functional k} (hf : Normalized f) (hg : Normalized g) :
    Normalized (f-g) := by
  intro w hw;rw [LinearMap.sub_apply,hf _ hw,hg _ hw,sub_zero]

theorem class_eq_iff {t : ℤ} {f g : Functional k} (hf : Normalized f) (hg : Normalized g)
    (hf' : barD t f = 0) (hg' : barD t g = 0) :
    readBar f = readBar g ↔ ∃ v : Functional k, Normalized v ∧ f-g=barD (t-1) v := by
  have hc : barD t (f-g) = 0 := by
    rw [← delta_apply,map_sub,delta_apply,delta_apply,hf',hg',sub_zero]
  rw [← kernel_exact (normalized_sub hf hg) hc,read_sub,sub_eq_zero]

theorem normalized_classification {f : Functional k} (hf : Normalized f) (hc : barD 0 f=0) :
    ∃! z : PowerSeries k × PowerSeries k, ∃ v : Functional k,
      Normalized v ∧ f - seriesBar z.1 z.2 = barD (-1) v := by
  have he (z : PowerSeries k × PowerSeries k) :
      readBar f = z ↔ ∃ v : Functional k, Normalized v ∧ f - seriesBar z.1 z.2 = barD (-1) v := by
    simpa only [read_seriesBar,Prod.mk.eta,zero_sub] using
      class_eq_iff hf (seriesBar_cycle z.1 z.2).1 hc (seriesBar_cycle z.1 z.2).2.2
  exact ⟨readBar f,(he _).mp rfl,fun z hz => ((he z).mpr hz).symm⟩

#print axioms primitive_formula
#print axioms kernel_exact
#print axioms class_eq_iff
#print axioms normalized_classification
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
