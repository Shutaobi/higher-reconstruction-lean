import HigherReconstruction.DiagonalStrictDegree

/-! # The exact defect consists of terms carrying one binary multiplication -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)
namespace Splitting
variable {f : StrictDG D E} (S : Splitting f)

def rem : Op k B :=
  E.b.comp S.H + S.H.comp E.b - (LinearMap.id - (diagonal S.Q).toLinearMap)

theorem rem_apply (w : V k B) :
    S.rem w = E.b (S.H w) + S.H (E.b w) - (w - diagonal S.Q w) := rfl

set_option maxHeartbeats 640000 in
theorem rem_head (a : L k B) (w : V k B) :
    S.rem (letter a * w) =
      letter (S.Q a) * S.rem w - left E (- S.K (θ h 1 a)) w
        + left E (S.Q a) (S.H w) - S.H (left E (θ h 1 a) w) := by
  have e : E.d (S.K a) = S.Q a - a - S.K (E.d a) :=
    eq_sub_of_add_eq (S.hom a)
  rw [rem_apply,S.head,map_sub,b_first,b_first,b_first,map_sub,map_sub,map_neg,
    S.head,S.head,S.thetaK,S.thetaQ,theta_twice,S.chainQ,theta_d,sign_one,
    neg_one_smul,e,rem_apply,map_mul,diagonal_letter]
  simp only [map_neg,map_sub,neg_mul,sub_mul,mul_sub,mul_add]
  abel

theorem rem_length (w : List B) : S.rem (word w) ∈ Short k B w.length := by
  induction w with
  | nil =>
    rw [word_nil,rem_apply,S.empty,E.b_zero,map_zero,map_zero,map_one,sub_self,add_zero,sub_zero]
    exact Submodule.zero_mem _
  | cons i w ih =>
    rw [cons,S.rem_head,List.length_cons]
    have hx := word_short (k:=k) w (Nat.lt_succ_self w.length)
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (cons_short _ ih)
      (filtered_left E _ hx)) (filtered_left E _ (S.filtered hx)))
      (S.filtered (filtered_left E _ hx))

theorem hom_filter {x : V k B} (hx : x ∈ Short k B (n+1)) :
    E.b (S.H x) + S.H (E.b x) - (x - diagonal f.f (diagonal S.G x)) ∈ Short k B n := by
  rw [S.projection,← S.rem_apply]
  apply map_mem_of_single
  intro w hw
  have l := mem_short.mp hx w hw
  exact short_mono (Nat.le_of_lt_succ l) (S.rem_length _)

#print axioms rem_head
#print axioms hom_filter
end Splitting
end StrictDG
end HigherReconstruction.Characteristic
end
