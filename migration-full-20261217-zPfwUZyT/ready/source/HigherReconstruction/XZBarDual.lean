import HigherReconstruction.XZBarFunctional

/-!
# Actual dual differential, cycles and signed primitive

The word space is an algebraic direct sum and its linear Hom contains
all sequences.  Pullback along the strong homotopy uses the negative
degree sign.  Degenerate words are explicitly projected out.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

theorem eval_scalar (t : ℤ) (f : Functional k) (c : k) (v : Outer k) :
    applyOuter t (c • f) v = c * applyOuter t f v := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,mul_add,h,h']
  | smul a _ h => rw [map_smul,map_smul,h,smul_eq_mul,smul_eq_mul];ring
  | base p w r => rw [eval_elem,eval_elem,LinearMap.smul_apply,smul_eq_mul];ring

def delta (t : ℤ) : Functional k →ₗ[k] Functional k where
  toFun f := barD t f
  map_add' f g := by
    apply LinearMap.ext;intro v
    rw [LinearMap.add_apply,barD_apply,barD_apply,barD_apply,outer_sum,mul_add]
  map_smul' a f := by
    apply LinearMap.ext;intro v
    simp only [LinearMap.smul_apply,barD_apply,eval_scalar,RingHom.id_apply,smul_eq_mul];ring

theorem delta_apply (t : ℤ) (f : Functional k) : delta t f = barD t f := rfl

theorem eval_both (t : ℤ) (f : Functional k) (p r : ℤ) {i : ℤ} {v : Outer k}
    (h : Gr outerDeg i v) :
    applyOuter t f (ol p (ort r v)) =
      sgn k (t*(p+r)) * mu k p r * mu k (p+r) (i+t) * applyOuter t f v := by
  rw [eval_left _ _ _ (gr_ort _ h),eval_right _ _ _ h,mul_add,sgn_sum,
    show i+r+t = r+(i+t) by omega]
  linear_combination
    (sgn k (t*p) * sgn k (t*r) * applyOuter t f v) * mu_assoc (k := k) p r (i+t)

theorem eval_delta (t : ℤ) (f : Functional k) (v : Outer k) :
    applyOuter (t+1) (barD t f) v = -sgn k t * applyOuter t f (barDiff v) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,mul_add,h,h']
  | smul a _ h => rw [map_smul,map_smul,map_smul,h,smul_eq_mul,smul_eq_mul];ring
  | base p w r =>
    rw [eval_elem,barDiff_elem,map_smul,smul_eq_mul,eval_both _ _ _ _ (gr_dBar _),
      barD_apply,add_mul,one_mul,sgn_sum,show deg w + (t+1)=deg w+1+t by omega]
    ring

theorem eval_cycle {t : ℤ} {f : Functional k} (hf : barD t f=0) (v : Outer k) :
    applyOuter t f (barDiff v) = 0 := by
  have h := eval_delta t f v
  rw [hf,apply_zero_outer] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by unfold sgn;split <;> simp)

theorem word_ext {f g : Functional k} (he : ∀ w, f (atom w) = g (atom w)) : f=g := by
  apply LinearMap.ext;intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single],map_smul,map_smul,he]

theorem delta_square (t : ℤ) {f : Functional k} (hn : Normalized f) :
    barD (t+1) (barD t f) = 0 := by
  apply word_ext; intro w
  by_cases hw : 0∈w
  · exact normalized_barD _ (normalized_barD _ hn) _ hw
  · rw [barD_apply,eval_delta,← diff_cell,diff_sq_cell _ hw,map_zero,mul_zero,mul_zero]
    rfl

def primitive (t : ℤ) (f : Functional k) : Functional k :=
  (applyOuter t f).comp (strong.comp (N.comp inner))

theorem primitive_atom (t : ℤ) (f : Functional k) (w : List ℤ) :
    primitive t f (atom w) = applyOuter t f (strong (N (unitCell w))) := by
  simp [primitive]
theorem primitive_normalized (t : ℤ) (f : Functional k) :
    Normalized (primitive t f) := by
  intro w hw;rw [primitive_atom,N_cell,if_pos hw,map_zero,map_zero]

theorem eval_primitive (t : ℤ) (f : Functional k) (v : Outer k) :
    applyOuter (t-1) (primitive t f) v = applyOuter t f (strong (N v)) := by
  induction v using induction_outer with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | smul _ _ h => simp only [map_smul,h]
  | base p w r =>
    rw [eval_elem,primitive_atom,N_elem,N_cell]
    by_cases hw : 0 ∈ w
    · simp [hw]
    · rw [if_neg hw,if_neg hw,generated,strong_left,strong_right,map_smul,map_smul,map_smul,
        smul_eq_mul,smul_eq_mul,eval_both _ _ _ _ (gr_strong (gr_unit _)),
        show deg w + (t-1)=deg w-1+t by omega]
      have hs : sgn k ((t-1)*(p+r)) = sgn k (t*(p+r)) * (sgn k p * sgn k r) := by
        rw [sub_mul,one_mul,sub_eq_add_neg,sgn_sum,show sgn k (-(p+r))=sgn k (p+r) by
          unfold sgn; split <;> split <;> first | rfl | omega,sgn_sum p r]
      rw [hs];ring

#print axioms eval_delta
#print axioms delta_square
#print axioms eval_primitive
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
