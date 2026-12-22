import HigherReconstruction.DiagonalNormalLittle
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open Small
variable {I : Type} [Fintype I] {a : A} {f : Space k A I n →ₗ[k] A}

theorem small_degree (hf : EMap (little P I n) (regular P) d f) (m : Cell I n) :
    f (single m 1 1) ∈ P.G (d+(m.count none:ℤ)) :=
  hf.deg (p:=(m.count none:ℤ)) (single_grade P m P.unit P.unit (by simp))

theorem small_actions (hf : EMap (little P I n) (regular P) d f) {r : ℤ} {a : A}
    (ha : a ∈ P.G r) (b : A) (z : Space k A I n) :
    f (actL n a (actR n b z)) = parity k (d*r) • (a * f z * b) := by
  rw [mul_assoc]
  exact hf.outside ha b z

theorem small_coeff (hf : EMap (little P I n) (regular P) d f)
    (m : Cell I n) {r : ℤ} {a : A} (ha : a ∈ P.G r) (b : A) :
    f (single m a b) = parity k (d*r) • (a * f (single m 1 1) * b) := by
  have h := small_actions hf ha b (single m 1 1)
  rw [actR_single,actL_single,mul_one,one_mul] at h
  exact h

theorem large_coeff {g : Outer k A n →ₗ[k] A}
    (hg : EMap (large P n) (regular P) d g)
    (w : Word k A n) {r : ℤ} {a : A} (ha : a ∈ P.G r) (b : A) :
    g (outer a w b) = parity k (d*r) • (a * g (outer 1 w 1) * b) := by
  rw [← large_pure P a b w,hg.outside ha,mul_assoc]
  rfl

theorem large_degree {g : Outer k A n →ₗ[k] A}
    (hg : EMap (large P n) (regular P) d g) {e : Fin n → ℤ} {v : Fin n → A}
    (h : ∀ i, v i ∈ P.G (e i)) :
    g (term 1 v 1) ∈ P.G (d+width e) := 
  hg.deg (p:=width e) (P.atom P.unit h P.unit (by simp))

#print axioms small_degree
#print axioms small_actions
#print axioms small_coeff
#print axioms large_degree
#print axioms large_coeff
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
