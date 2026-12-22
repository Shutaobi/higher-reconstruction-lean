import HigherReconstruction.HHBarCharHExtUnaryConjugate

/-! A strict tensor extension cannot feed a larger word into the
unary/binary suspended operations of a literal dg endpoint. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.K.HExt.Unary
universe u v w
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 105000

private theorem strictWord_degreeLength31 {I : Type*} (w : List I) :
    degree (fun _ : I => (1:ℤ)) w = (w.length : ℤ) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have e : degree (fun _ : I => (1:ℤ)) (i::w) =
        1 + degree (fun _ : I => (1:ℤ)) w := rfl
    rw [e,ih,List.length_cons]
    omega

theorem strictPresented_taylor_diagonal_large31
    (u : Letters k A →ₗ[k] Letters k B) (s : List B → Letters k B)
    (tail : ∀ z : List B, 2 < z.length → s z = 0)
    (w : List A) (hw : 2 < w.length) :
    taylor s (diagonal u (word w)) = 0 := by
  have ug : Graded (fun _ : A => (1:ℤ)) (fun _ : B => (1:ℤ)) (Taylor.strict u) :=
    Taylor.strict_graded _ (fun _ _ _ => rfl)
  have hword := expand_word_grade (Taylor.strict u) (fun _ : A => (1:ℤ))
    (fun _ : B => (1:ℤ)) ug w
  rw [Taylor.diagonal_expand] at hword
  refine linear_kill (taylor s) (P:=fun z => 2 < z.length) ?_ ?_
  · intro z hz
    cases z with
    | nil => exact (by simp at hz : False).elim
    | cons a z =>
      rw [taylor_word]
      exact tail (a::z) hz
  · apply Finsupp.mem_supported.mpr
    intro z hz
    have e := (Finsupp.mem_supported.mp hword) hz
    change degree (fun _ : B => (1:ℤ)) (FreeMonoid.toList z) =
      degree (fun _ : A => (1:ℤ)) w at e
    rw [strictWord_degreeLength31,strictWord_degreeLength31] at e
    change 2 < (FreeMonoid.toList z).length
    omega

#print axioms strictPresented_taylor_diagonal_large31
end HigherReconstruction.Characteristic.Unfold
