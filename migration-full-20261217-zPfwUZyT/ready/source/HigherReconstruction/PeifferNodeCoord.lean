import HigherReconstruction.PeifferNodeEval

/-! # Polynomial inclusion in formal coordinates -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]


def coord (p : Poly) : Triple k →ₗ[k] k where
  toFun x := coeff p.1 (coeff p.2.2 (coeff p.2.1 x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' c x := by rw [coeff_smul,coeff_smul,coeff_smul];rfl

theorem coord_mono (p q : Poly) :
    coord (k:=k) p (C (C X)^q.1 * (X^q.2.1 * C X^q.2.2)) =
      if p=q then (1:k) else 0 := by
  change coeff p.1 (coeff p.2.2 (coeff p.2.1 (C (C X)^q.1 * (X^q.2.1 * C X^q.2.2) : Triple k))) = _
  rw [←map_pow,←map_pow,←map_pow,coeff_C_mul,coeff_mul_C,coeff_X_pow]
  by_cases a : p.2.1=q.2.1
  · rw [if_pos a,one_mul,coeff_C_mul,coeff_X_pow]
    by_cases b : p.2.2=q.2.2
    · rw [if_pos b,mul_one,coeff_X_pow]
      simp only [Prod.ext_iff,a,b,and_self,and_true]
    · rw [if_neg b,mul_zero,map_zero,if_neg (by intro h;exact b (h ▸ rfl))]
  · rw [if_neg a,zero_mul,mul_zero,map_zero,map_zero,if_neg (by intro h;exact a (h ▸ rfl))]

theorem coord_ev (s : (reflection k).base) (hs : s.val = C (C X)) (p : Poly)
    (f : Poly →₀ k) : coord p (ev (reflection k) s f) = f p := by
  induction f using Finsupp.induction with
  | zero => rw [map_zero,map_zero,Finsupp.zero_apply]
  | single_add q c f _ _ ih =>
    rw [map_add,map_add,ih,Finsupp.add_apply,ev_single,map_smul,hs]
    change c • coord p (C (C X)^q.1 * (X^q.2.1 * C X^q.2.2)) + f p = _
    rw [coord_mono,Finsupp.single_apply,smul_eq_mul]
    by_cases h : p=q
    · rw [if_pos h,if_pos h.symm,mul_one]
    · rw [if_neg h,if_neg (Ne.symm h),mul_zero]

theorem ev_injective (s : (reflection k).base) (hs : s.val = C (C X)) :
    Function.Injective (ev (reflection k) s) := by
  intro f g h
  exact Finsupp.ext fun p => by rw [←coord_ev s hs p f,←coord_ev s hs p g,h]

#print axioms coord_ev
#print axioms ev_injective
end HigherReconstruction.ResidueDual.Node.Cech

