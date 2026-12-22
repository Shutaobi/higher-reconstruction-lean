import HigherReconstruction.PeifferKoszulPlace

/-! # Three successive signed cones and the surviving top sign -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive HHBarMap HHArityCone MulOpposite
universe u
variable {k Λ I X Y F : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y]


open FiniteQuotient
variable {Q R T : Type u}
  [AddCommGroup Q] [Module k Q] [Module Λᵐᵒᵖ Q] [IsScalarTower k Λᵐᵒᵖ Q]
  [AddCommGroup R] [Module k R] [Module Λᵐᵒᵖ R] [IsScalarTower k Λᵐᵒᵖ R]
  [AddCommGroup T] [Module k T] [Module Λᵐᵒᵖ T] [IsScalarTower k Λᵐᵒᵖ T]
  [Module.Projective Λᵐᵒᵖ F] [Module.Projective Λᵐᵒᵖ Q]
  [Module.Projective Λᵐᵒᵖ R] [Module.Projective Λᵐᵒᵖ T]
  (h : Shape P) (L : LengthThree Λᵐᵒᵖ X F Q R T)

set_option maxHeartbeats 1000000

theorem sequence_of_kernel {A B C : Type u} [Ring A] [AddCommGroup B] [Module A B]
    [AddCommGroup C] [Module A C] (p : B →ₗ[A] C) (b : B) :
    p b = 0 ↔ ∃ x, (LinearMap.ker p).subtype x = b :=
  ⟨fun z => ⟨⟨b,z⟩,rfl⟩,fun ⟨x,e⟩ => e ▸ x.property⟩

def tailOne : Resolution P (rightAct k Λ (LinearMap.ker L.cover₁)) :=
  combine L.d₃ (base h T) h L.cover₂ L.inject L.epi₂ L.kernel₃

def tailTwo : Resolution P (rightAct k Λ (LinearMap.ker L.aug)) :=
  combine (LinearMap.ker L.cover₁).subtype (tailOne h L) h L.cover₁
    (LinearMap.ker L.cover₁).subtype_injective L.epi₁ (sequence_of_kernel _)

def four : Resolution P (rightAct k Λ X) :=
  combine (LinearMap.ker L.aug).subtype (tailTwo h L) h L.aug
    (LinearMap.ker L.aug).subtype_injective L.onto (sequence_of_kernel _)

def topTerm : Term (four h L) 3 T :=
  Term.shift h _ (tailTwo h L) _ _ _ _
    (Term.shift h _ (tailOne h L) _ _ _ _
      (Term.shift h _ (base h T) _ _ _ _ (Term.baseTerm h) (by decide)) (by decide)) (by decide)

def previousTerm : Term (four h L) 2 R :=
  Term.shift h _ (tailTwo h L) _ _ _ _
    (Term.shift h _ (tailOne h L) _ _ _ _
      (Term.head h _ (base h T) _ _ _ _ (fun _ hx =>
        off_zero (P:=P) (X:=T) (i:=1) (by decide) hx)) (by decide)) (by decide)

theorem bounded_four : Bounded (four h L) 3 :=
  prepend_bound _ _ _ _ _ _ _ (prepend_bound _ _ _ _ _ _ _
    (prepend_bound _ _ _ _ _ _ _ (base_bounded (X:=T) h)))

theorem last_map (x : T) :
    (four h L).dg.δ ((topTerm h L).i x) = (previousTerm h L).i (L.d₃ x) := by
  change ((L.cover₁ 0).val, -((L.cover₂ 0).val, -(L.d₃ x,-(0:T)))) =
    ((0:F),(0:Q),L.d₃ x,(0:T))
  rw [map_zero,map_zero]
  simp

#print axioms four
#print axioms last_map
#print axioms bounded_four
end HigherReconstruction.PeifferBar.NCCR.Ord
