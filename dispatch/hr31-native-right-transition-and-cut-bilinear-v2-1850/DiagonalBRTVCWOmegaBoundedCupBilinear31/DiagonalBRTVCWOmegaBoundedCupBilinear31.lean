import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupConvolution31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRowLinear31

/-! The original bounded normalized finite cut sum is bilinear on
the actual full carriers at fixed Ω stages. The explicit arity casts
are additive and k-linear by equality induction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

private abbrev atCut31 (A C : BoundedCoh R) (q i : ℤ) (v n : ℕ) :=
  RowAt k (A.term i) (C.term (idx q n v i)) n v

private theorem cast_cut_add31 (A C : BoundedCoh R) (q i : ℤ) (v : ℕ)
    {m n : ℕ} (e : m = n) (a b : atCut31 k A C q i v m) :
    cast (congrArg (atCut31 k A C q i v) e) (a+b) =
      cast (congrArg (atCut31 k A C q i v) e) a +
      cast (congrArg (atCut31 k A C q i v) e) b := by
  cases e
  rfl

private theorem cast_cut_smul31 (A C : BoundedCoh R) (q i : ℤ) (v : ℕ)
    {m n : ℕ} (e : m = n) (a : atCut31 k A C q i v m) (c : k) :
    cast (congrArg (atCut31 k A C q i v) e) (c • a) =
      c • cast (congrArg (atCut31 k A C q i v) e) a := by
  cases e
  rfl

theorem boundedCupStage_add_left31 (r s : ℤ) (t uₒ : ℕ)
    (a a' : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    boundedCupStage31 k r s t uₒ (a+a') b =
      boundedCupStage31 k r s t uₒ a b + boundedCupStage31 k r s t uₒ a' b := by
  funext n i
  simp only [boundedCupStage31,cupCutAtArity31,boundedCupCut31,Pi.add_apply,
    cupRow_add_left31,LinearMap.comp_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e : j.val+(n-j.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  exact cast_cut_add31 k A C (r+s) i (t+uₒ) e
    (boundedCupCut31 k r s t uₒ j.val (n-j.val) a b i)
    (boundedCupCut31 k r s t uₒ j.val (n-j.val) a' b i)

theorem boundedCupStage_add_right31 (r s : ℤ) (t uₒ : ℕ)
    (a : Carrier k A B t r) (b b' : Carrier k B C uₒ s) :
    boundedCupStage31 k r s t uₒ a (b+b') =
      boundedCupStage31 k r s t uₒ a b + boundedCupStage31 k r s t uₒ a b' := by
  funext n i
  simp only [boundedCupStage31,cupCutAtArity31,boundedCupCut31,Pi.add_apply,
    cupRow_add_right31,LinearMap.comp_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e : j.val+(n-j.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  exact cast_cut_add31 k A C (r+s) i (t+uₒ) e
    (boundedCupCut31 k r s t uₒ j.val (n-j.val) a b i)
    (boundedCupCut31 k r s t uₒ j.val (n-j.val) a b' i)

theorem boundedCupStage_smul_left31 (r s : ℤ) (t uₒ : ℕ) (c : k)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    boundedCupStage31 k r s t uₒ (c • a) b =
      c • boundedCupStage31 k r s t uₒ a b := by
  funext n i
  simp only [boundedCupStage31,cupCutAtArity31,boundedCupCut31,Pi.smul_apply,
    cupRow_smul_left31,LinearMap.comp_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : j.val+(n-j.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  exact cast_cut_smul31 k A C (r+s) i (t+uₒ) e
    (boundedCupCut31 k r s t uₒ j.val (n-j.val) a b i) c

theorem boundedCupStage_smul_right31 (r s : ℤ) (t uₒ : ℕ) (c : k)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    boundedCupStage31 k r s t uₒ a (c • b) =
      c • boundedCupStage31 k r s t uₒ a b := by
  funext n i
  simp only [boundedCupStage31,cupCutAtArity31,boundedCupCut31,Pi.smul_apply,
    cupRow_smul_right31,LinearMap.comp_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : j.val+(n-j.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  exact cast_cut_smul31 k A C (r+s) i (t+uₒ) e
    (boundedCupCut31 k r s t uₒ j.val (n-j.val) a b i) c

def boundedCupBilinear31 (r s : ℤ) (t uₒ : ℕ) :
    Carrier k A B t r →ₗ[k] Carrier k B C uₒ s →ₗ[k] Carrier k A C (t+uₒ) (r+s) where
  toFun a :=
    { toFun := boundedCupStage31 k r s t uₒ a
      map_add' := boundedCupStage_add_right31 k r s t uₒ a
      map_smul' := fun c b => boundedCupStage_smul_right31 k r s t uₒ c a b }
  map_add' a a' := LinearMap.ext fun b => boundedCupStage_add_left31 k r s t uₒ a a' b
  map_smul' c a := LinearMap.ext fun b => boundedCupStage_smul_left31 k r s t uₒ c a b

#print axioms boundedCupStage_add_left31
#print axioms boundedCupStage_add_right31
#print axioms boundedCupStage_smul_left31
#print axioms boundedCupStage_smul_right31
#print axioms boundedCupBilinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
