import HigherReconstruction.PeifferWindowAdjoin
import HigherReconstruction.PeifferAdjoin

/- Universe-polymorphic target version of the actual freely killing algebra.
A degree-zero closed representation for which the idempotent has become
a boundary canonically extends (after e s e normalization) to a strictly
graded dg morphism on the entire algebra, not only its first words.
No quasi-isomorphism or desired contraction-algebra theorem is assumed. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive.COS HHBarMap.DGSide
namespace NativeWideHAdjoin85
universe u v
/-- Only the original homogeneous product and differential laws used
in the universal evaluation. Unlike COS.AlgebraDG the target carrier
may live above the field's universe. -/
structure Target (k : Type u) [Field k] where
  T : Type v
  [ring : Ring T]
  [alg : Algebra k T]
  W : ℤ → Submodule k T
  d : T →ₗ[k] T
  product : ∀ {i j : ℤ} {x y : T}, x ∈ W i → y ∈ W j → x*y ∈ W (i+j)
  leibniz : ∀ {i : ℤ} {x : T}, x ∈ W i → ∀ y : T,
    d (x*y) = d x*y + BarCoderivation.koszulSign k i • (x*d y)

attribute [instance] Target.ring Target.alg

structure Evaluation {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (X : HAdjoin.Data k Λ) (Y : Target.{u,v} k) where
  alg : X.Q →ₐ[k] Y.T
  grade : ∀ {i : ℤ} {a : X.Q}, a ∈ X.signedPiece i → alg a ∈ Y.W i
  chain : ∀ a, alg (X.d a) = Y.d (alg a)

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
variable (X : HAdjoin.Data k Λ) (Y : Target.{u,v} k)
variable (f : Λ →ₐ[k] Y.T)
variable (fgrade : ∀ a : Λ, f a ∈ Y.W 0) (fclosed : ∀ a : Λ, Y.d (f a) = 0)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1800000

variable (s : Y.T) (sg : s ∈ Y.W (-1)) (sd : Y.d s = f X.e)

def nativeBoothNormalizedH85 : Y.T := f X.e * s * f X.e

private theorem nativeBoothIdem85 : f X.e * f X.e = f X.e := by
  rw [← map_mul, X.words.he]

include fgrade sg in
theorem nativeBoothNormalizedHGrade85 : nativeBoothNormalizedH85 X Y f s ∈ Y.W (-1) := by
  have a := Y.product (fgrade X.e) sg
  have b := Y.product a (fgrade X.e)
  exact b

theorem nativeBoothNormalizedHLeft85 :
    f X.e * nativeBoothNormalizedH85 X Y f s = nativeBoothNormalizedH85 X Y f s := by
  unfold nativeBoothNormalizedH85
  rw [← mul_assoc, ← mul_assoc, nativeBoothIdem85 X Y f]

theorem nativeBoothNormalizedHRight85 :
    nativeBoothNormalizedH85 X Y f s * f X.e = nativeBoothNormalizedH85 X Y f s := by
  unfold nativeBoothNormalizedH85
  rw [mul_assoc (f X.e * s), nativeBoothIdem85 X Y f]

include fgrade fclosed sg sd in
theorem nativeBoothNormalizedHD85 : Y.d (nativeBoothNormalizedH85 X Y f s) = f X.e := by
  have ha : Y.d (f X.e * s) = f X.e := by
    rw [Y.leibniz (fgrade X.e), fclosed, sd, zero_mul, zero_add,
      PeifferBar.Windows.sign_nat, show (0:ℤ).natAbs=0 by decide, pow_zero, one_smul,
      nativeBoothIdem85 X Y f]
  unfold nativeBoothNormalizedH85
  rw [Y.leibniz (Y.product (fgrade X.e) sg), ha, fclosed, mul_zero,
    smul_zero, add_zero, nativeBoothIdem85 X Y f]

def nativeBoothStrictEvalAlg85 : X.Q →ₐ[k] Y.T :=
  X.eval f (nativeBoothNormalizedH85 X Y f s)
    (nativeBoothNormalizedHLeft85 X Y f s) (nativeBoothNormalizedHRight85 X Y f s)

theorem nativeBoothStrictEvalCoeff85 (a : Λ) :
    nativeBoothStrictEvalAlg85 X Y f s (X.i a) = f a :=
  X.eval_i _ _ _ _ a

theorem nativeBoothStrictEvalH85 :
    nativeBoothStrictEvalAlg85 X Y f s X.hc = nativeBoothNormalizedH85 X Y f s :=
  X.eval_hc _ _ _ _

include fgrade sg in
private theorem nativeBoothStrictEvalPiece85 {n : ℕ} {a : X.Q} (ha : a ∈ X.piece n) :
    nativeBoothStrictEvalAlg85 X Y f s a ∈ Y.W (- (n:ℤ)) := by
  apply X.eval_homogeneous f (nativeBoothNormalizedH85 X Y f s)
    (nativeBoothNormalizedHLeft85 X Y f s) (nativeBoothNormalizedHRight85 X Y f s)
    (fun j : ℕ => Y.W (-(j:ℤ))) _ fgrade
      (nativeBoothNormalizedHGrade85 X Y f fgrade s sg) ha
  intro m n a b h₁ h₂
  have h := Y.product h₁ h₂
  rw [show -(↑m:ℤ) + -(↑n:ℤ) = -(↑(n+m):ℤ) by omega] at h
  exact h

include fgrade fclosed sg sd in
private theorem nativeBoothStrictEvalWordChain85 {n : ℕ} (w : HAdjoin.Word Λ n) :
    Y.d (nativeBoothStrictEvalAlg85 X Y f s (X.word w)) =
      nativeBoothStrictEvalAlg85 X Y f s (X.d (X.word w)) := by
  let g := nativeBoothStrictEvalAlg85 X Y f s
  let t := nativeBoothNormalizedH85 X Y f s
  have hg₁ (a : Λ) : g (X.i a) = f a := nativeBoothStrictEvalCoeff85 X Y f s a
  have hg₂ : g X.hc = t := nativeBoothStrictEvalH85 X Y f s
  induction w with
  | atom a =>
    change Y.d (g (X.i a)) = g (X.d (X.i a))
    rw [hg₁, fclosed, X.d_i, map_zero]
  | @more n a w ih =>
    have hgrade : f a * t ∈ Y.W (-1) :=
      Y.product (fgrade a) (nativeBoothNormalizedHGrade85 X Y f fgrade s sg)
    have hd : Y.d (f a*t) = f a*f X.e := by
      rw [Y.leibniz (fgrade a), fclosed, zero_mul, zero_add,
        PeifferBar.Windows.sign_nat, show (0:ℤ).natAbs=0 by decide, pow_zero, one_smul]
      exact congrArg (fun z => f a*z) (nativeBoothNormalizedHD85 X Y f fgrade fclosed s sg sd)
    have hdX : X.d (X.i a*X.hc) = X.i a*X.i X.e := by
      rw [X.leibniz,X.d_i,X.d_h,X.sign_i,zero_mul,zero_add]
    have hsX : X.sign (X.i a*X.hc) = -(X.i a*X.hc) := by
      rw [map_mul,X.sign_i,X.sign_h]
      exact mul_neg (X.i a) X.hc
    change Y.d (g (X.i a * X.hc * X.word w)) =
      g (X.d (X.i a * X.hc * X.word w))
    rw [map_mul g, map_mul g, hg₁, hg₂, Y.leibniz hgrade, hd,
      PeifferBar.Windows.sign_nat, show (-1:ℤ).natAbs=1 by decide, pow_one,
      neg_one_smul, ih, X.leibniz, hdX, hsX]
    simp only [map_add, map_mul, map_neg, hg₁, hg₂, neg_mul]
    rfl

include fgrade fclosed sg sd in
private theorem nativeBoothStrictEvalChain85 (q : X.Q) :
    nativeBoothStrictEvalAlg85 X Y f s (X.d q) =
      Y.d (nativeBoothStrictEvalAlg85 X Y f s q) := by
  let g := nativeBoothStrictEvalAlg85 X Y f s
  let L : X.Q →ₗ[k] Y.T := g.toLinearMap.comp X.d - Y.d.comp g.toLinearMap
  have hpiece : ∀ n, X.piece n ≤ LinearMap.ker L := by
    intro n
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    change g (X.d (X.word w)) - Y.d (g (X.word w)) = 0
    exact sub_eq_zero.mpr (nativeBoothStrictEvalWordChain85 X Y f fgrade fclosed s sg sd w).symm
  have h := iSup_le hpiece
  rw [X.piece_span] at h
  have hq : q ∈ LinearMap.ker L := h (Submodule.mem_top)
  exact sub_eq_zero.mp (show g (X.d q) - Y.d (g q) = 0 from hq)

/-- Strict canonical Q map extending the given closed ordinary action.
The only degree −1 value is built from a genuine boundary of the image
of the *same* idempotent. -/
def nativeBoothStrictEval85 : Evaluation X Y where
  alg := nativeBoothStrictEvalAlg85 X Y f s
  grade := by
    intro i a ha
    by_cases h : 0 < i
    · rw [X.signed_pos h,Submodule.mem_bot] at ha
      rw [ha,map_zero]
      exact (Y.W i).zero_mem
    · have h' : i≤0 := le_of_not_gt h
      rw [X.signed_nonpos h'] at ha
      have h₁ := nativeBoothStrictEvalPiece85 X Y f fgrade s sg ha
      rw [show -(↑i.natAbs:ℤ) = i by omega] at h₁
      exact h₁
  chain := nativeBoothStrictEvalChain85 X Y f fgrade fclosed s sg sd

theorem nativeBoothStrictEval_onCoeff85 (a : Λ) :
    (nativeBoothStrictEval85 X Y f fgrade fclosed s sg sd).alg (X.i a) = f a :=
  nativeBoothStrictEvalCoeff85 X Y f s a

#print axioms nativeBoothStrictEval85
#print axioms nativeBoothStrictEval_onCoeff85
end NativeWideHAdjoin85
end HigherReconstruction.PeifferBar.Adjoined
end
