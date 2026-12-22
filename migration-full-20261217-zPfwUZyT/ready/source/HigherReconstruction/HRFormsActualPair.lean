import HigherReconstruction.HRFormsFinitePair

noncomputable section
namespace HigherReconstruction.HRForms.Pair
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {n : ℕ}

theorem pure_combined (B : Pair k) (p q e f : ℤ)
    (x : ∀ m, B.left.G m) (y : ∀ m, B.right.G m)
    (hx : ∀ i j h, B.left.down i j h (x j) = x i)
    (hy : ∀ i j h, B.right.down i j h (y j) = y i)
    (a : piece k n e) (b : piece k n f) (j : ℕ) (z : B.out.G j)
    (h : B.raw j (x j) (y j) = χ k p • z) :
    (B.value q e f (B.left.pureSection x hx a) (B.right.pureSection y hy b)).val j =
      χ k (e*q+p) • (z ⊗ₜ[k] (a.val*b.val)) := by
  rw [value_at]
  change binary n q e f (B.raw j) (x j ⊗ₜ[k] a) (y j ⊗ₜ[k] b) = _
  rw [binary_pure,h,← TensorProduct.smul_tmul',← mul_smul,sign_sum]

#print axioms pure_combined
end HigherReconstruction.HRForms.Pair

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 95000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {W n m : ℕ}

variable (o : Weight.Labels I) (P : Palette k I)
variable (W) (p q : ℤ)
variable {e f : ℤ}
theorem poly_cut_pure (x : Weight.Pos k I W (p+1)) (y : Weight.Pos k I W (q+1))
    (a : piece k n e) (b : piece k n f) (j : ℕ) :
    let B := polyPair (k:=k) (o:=o) (W:=W) (p:=p) (q:=q)
    (B.value q e f
      (B.left.pureSection (fun m => Weight.window k I W (p+1) m x) (fun _ _ _ => rfl) a)
      (B.right.pureSection (fun m => Weight.window k I W (q+1) m y) (fun _ _ _ => rfl) b)).val j =
    Weight.χ k (e*q+p) •
      (Weight.window k I W ((p+1)+(q+1)) j (Weight.Shell.B o k W (p+1) (q+1) x y) ⊗ₜ[k]
        (a.val*b.val)) := by
  intro B
  exact HRForms.Pair.pure_combined B p q e f
    (fun m => Weight.window k I W (p+1) m x)
    (fun m => Weight.window k I W (q+1) m y)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) a b j
    (Weight.window k I W ((p+1)+(q+1)) j (Weight.Shell.B o k W (p+1) (q+1) x y))
    (congrArg (fun z : Weight.Trunc k I W ((p+1)+(q+1)) j => Weight.χ k p • z)
      (Weight.Shell.cut_b (m:=j) (o:=o) x y))

theorem normalized_cut_pure (x : Pos P .even (W:ℤ) (p+1)) (y : Pos P .even (W:ℤ) (q+1))
    (a : piece k n e) (b : piece k n f) (j : ℕ) :
    let B := normalizedPair (P:=P) (W:=W) (p:=p) (q:=q)
    (B.value q e f
      (B.left.pureSection (fun m => IntervalQuotient.cut P .even (W:ℤ) (p+1) m x) (fun _ _ _ => rfl) a)
      (B.right.pureSection (fun m => IntervalQuotient.cut P .even (W:ℤ) (q+1) m y) (fun _ _ _ => rfl) b)).val j =
    Weight.χ k (e*q+p) •
      (IntervalQuotient.cut P .even (W:ℤ) ((p+1)+(q+1)) j
        (IntervalQuotient.B P .even (W:ℤ) (p+1) (q+1) x y) ⊗ₜ[k] (a.val*b.val)) := by
  intro B
  exact HRForms.Pair.pure_combined B p q e f
    (fun m => IntervalQuotient.cut P .even (W:ℤ) (p+1) m x)
    (fun m => IntervalQuotient.cut P .even (W:ℤ) (q+1) m y)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) a b j
    (IntervalQuotient.cut P .even (W:ℤ) ((p+1)+(q+1)) j
      (IntervalQuotient.B P .even (W:ℤ) (p+1) (q+1) x y)) rfl

#print axioms poly_cut_pure
#print axioms normalized_cut_pure
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
