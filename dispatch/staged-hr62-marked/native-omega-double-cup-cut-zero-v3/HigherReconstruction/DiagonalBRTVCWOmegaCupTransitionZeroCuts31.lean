import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupBilinear31

/-! The actual arity-zero edge cuts when either original Ω-stage
transition is placed inside the normalized finite cup sum. No
additional zero-support assumption on either cochain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx transitionStage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}
variable {M N P : Coh R} {p m t uₒ : ℕ}

theorem cupRow_zero_left31 (r s : ℤ) (g : RowAt k N P m uₒ) :
    cupRow31 k r s (0 : RowAt k M N p t) g = 0 := by
  simpa only [zero_smul] using (cupRow_smul_left31 k r s (0 : k) (0 : RowAt k M N p t) g)

theorem cupRow_zero_right31 (r s : ℤ) (f : RowAt k M N p t) :
    cupRow31 k r s f (0 : RowAt k N P m uₒ) = 0 := by
  simpa only [zero_smul] using (cupRow_smul_right31 k r s (0 : k) f (0 : RowAt k N P m uₒ))

theorem boundedCupCut_trans_first_zero31 (r s : ℤ) (t uₒ m : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    boundedCupCut31 k r s (t+1) uₒ 0 m (transitionStage k r t a) b i = 0 := by
  simp only [boundedCupCut31,transitionStage,cupRow_zero_left31,LinearMap.comp_zero]

theorem boundedCupCut_trans_second_zero31 (r s : ℤ) (t uₒ p : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    boundedCupCut31 k r s t (uₒ+1) p 0 a (transitionStage k s uₒ b) i = 0 := by
  simp only [boundedCupCut31,transitionStage,cupRow_zero_right31,LinearMap.comp_zero]

private theorem cast_cut_zero31 (A C : BoundedCoh R) (q i : ℤ) (v : ℕ)
    {m n : ℕ} (h : m = n) :
    cast (congrArg (fun a : ℕ => RowAt k (A.term i) (C.term (idx q a v i)) a v) h)
      (0 : RowAt k (A.term i) (C.term (idx q m v i)) m v) = 0 := by
  cases h
  rfl

theorem cupCutAtArity_trans_first_zero31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    cupCutAtArity31 k r s (t+1) uₒ n (transitionStage k r t a) b i 0 = 0 := by
  let j : Fin (n+1) := 0
  have hj : j.val = 0 := by simp [j]
  have hz : boundedCupCut31 k r s (t+1) uₒ j.val (n-j.val) (transitionStage k r t a) b i = 0 := by
    rw [hj]
    exact boundedCupCut_trans_first_zero31 k r s t uₒ (n-0) a b i
  unfold cupCutAtArity31
  rw [hz]
  exact cast_cut_zero31 k A C (r+s) i ((t+1)+uₒ)
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

theorem cupCutAtArity_trans_second_last31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    cupCutAtArity31 k r s t (uₒ+1) n a (transitionStage k s uₒ b) i (Fin.last n) = 0 := by
  have hz : boundedCupCut31 k r s t (uₒ+1) (Fin.last n).val (n-(Fin.last n).val)
      a (transitionStage k s uₒ b) i = 0 := by
    have he : n-(Fin.last n).val = 0 := Nat.sub_self n
    rw [he]
    exact boundedCupCut_trans_second_zero31 k r s t uₒ (Fin.last n).val a b i
  unfold cupCutAtArity31
  rw [hz]
  exact cast_cut_zero31 k A C (r+s) i (t+(uₒ+1))
    (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt))

theorem cupCut_right_arity_succ31 (n : ℕ) (j : Fin (n+1)) :
    (n+1)-j.val = (n-j.val)+1 := by
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  omega

theorem cupCut_left_arity_succ31 (n : ℕ) (j : Fin (n+1)) :
    (n+1)-(j.val+1) = n-j.val := by omega

#print axioms boundedCupCut_trans_first_zero31
#print axioms boundedCupCut_trans_second_zero31
#print axioms cupCutAtArity_trans_first_zero31
#print axioms cupCutAtArity_trans_second_last31
#print axioms cupCut_right_arity_succ31
#print axioms cupCut_left_arity_succ31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
