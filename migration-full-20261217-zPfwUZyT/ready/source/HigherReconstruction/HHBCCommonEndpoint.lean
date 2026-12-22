import HigherReconstruction.HHBCCommonObjectwise
/-! Two endpoint packets using one and the same whole minimal table. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarCoderivation BarVariation HHBarMap
open HHPrimitive.Anchor
universe u
variable {k A O : Type u} [Field k] {H : Incidence A O}
  {g : A → ℤ} {unit : O → A} {m : Ops k A}

/-- Actual readouts of one selected endpoint in the fixed whole model.
The bar and projector equations are the exported checks of the marked
path, expressed in the same labels, not a new choice of higher rows. -/
structure EndpointRead (D : Objectwise H g unit m)
    (t : O) {C : Type u} (a : C → ℤ) (uC : C) (s : Ops k C) where
  f : List C → Letters k (HomLabel H t t)
  mark : Letters k C ≃ₗ[k] Letters k (HomLabel H t t)
  first : unary f = mark.toLinearMap
  sourceMinimal : Minimal a s
  empty : f [] = 0
  strict : Strict uC (D.corner_unit t) f
  bar : (expand f).comp (insertionBar a s) =
    (insertionBar (g ∘ Subtype.val) (atObject H t m)).comp (expand f)
  grade : ∀ i, (project (g ∘ Subtype.val) i).comp (expand f) =
    (expand f).comp (project a i)
  gradeBack : ∀ i, (project a i).comp (expand (backTerms f mark first)) =
    (expand (backTerms f mark first)).comp (project (g ∘ Subtype.val) i)

namespace EndpointRead
variable {D : Objectwise H g unit m} {t : O} {C : Type u}
    {a : C → ℤ} {uC : C} {s : Ops k C}
    (q : EndpointRead D t a uC s)
def packet : AnchoredArrow k A C H t := fromMinimalPath m s q.f q.mark

theorem valid : (packet q).Valid g a :=
  Corner.packet m s q.f q.mark q.first q.sourceMinimal D.minimal
    (D.corner_closed t) q.empty q.bar q.grade q.gradeBack

theorem strict_packet : Strict uC (D.corner_unit t) (packet q).arrow := q.strict
end EndpointRead

theorem both_readouts (D : Objectwise H g unit m)
    {X Y : Type u} {e t : O} {a : X → ℤ} {b : Y → ℤ}
    {u₀ : X} {u₁ : Y} {s₀ : Ops k X} {s₁ : Ops k Y}
    (P : EndpointRead D e a u₀ s₀) (Q : EndpointRead D t b u₁ s₁) :
    P.packet.base = Q.packet.base ∧ P.packet.Valid g a ∧ Q.packet.Valid g b ∧
      Strict u₀ (D.corner_unit e) P.packet.arrow ∧
      Strict u₁ (D.corner_unit t) Q.packet.arrow :=
  ⟨rfl,P.valid,Q.valid,P.strict_packet,Q.strict_packet⟩

#print axioms both_readouts
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
