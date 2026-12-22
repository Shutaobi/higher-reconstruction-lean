import HigherReconstruction.PeifferOrdShape

/-! # A projective right module in degree zero is K-projective
The submodules of piecewise cycles and candidate primitives are Λ-linear
for a genuine ordinary dg presentation, so the lift uses projectivity
over Λ and not a k-linear section of boundaries. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

variable (h : Shape P) (W : Target P Y) [Module.Projective Λᵐᵒᵖ X]

include h in
theorem lift (acyclic : W.Acyclic) (p : ℤ) (f : X →ₗ[k] Y)
    (lin : ∀ x b, f (op b • x) = W.action.act b (f x))
    (grade : ∀ x, f x ∈ W.weight p) (cycle : ∀ x, W.δ (f x) = 0) :
    ∃ g : X →ₗ[k] Y, (∀ x b, g (op b • x) = W.action.act b (g x)) ∧
      (∀ x, g x ∈ W.weight (p-1)) ∧ ∀ x, W.δ (g x) = f x := by
  letI := opp W.action
  letI := opp_tower W.action
  let U : Submodule Λᵐᵒᵖ Y := {
    carrier := W.weight (p-1)
    zero_mem' := Submodule.zero_mem _
    add_mem' := fun a b => Submodule.add_mem _ a b
    smul_mem' := fun a _ g => closed h W g (unop a) }
  let V : Submodule Λᵐᵒᵖ Y := {
    carrier := {x | x ∈ W.weight p ∧ W.δ x = 0}
    zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
    add_mem' := fun a b => ⟨Submodule.add_mem _ a.1 b.1,
      by rw [map_add,a.2,b.2,add_zero]⟩
    smul_mem' := fun a x g => ⟨closed h W g.1 (unop a), by
      change W.δ (W.action.act (unop a) x) = 0
      rw [deriv h W g.1,g.2,map_zero]⟩ }
  let δ : U →ₗ[Λᵐᵒᵖ] V := {
    toFun x := ⟨W.δ x.val,by
      have e := W.δ_grade (p-1) x.val x.property
      rw [sub_add_cancel] at e
      exact ⟨e,W.square _⟩⟩
    map_add' a b := Subtype.ext (map_add W.δ a.val b.val)
    map_smul' b a := Subtype.ext (deriv h W (j:=p-1) a.property (unop b)) }
  have onto : Function.Surjective δ := by
    intro y
    obtain ⟨x,g,e⟩ := acyclic p y.val y.property.1 y.property.2
    exact ⟨⟨x,g⟩,Subtype.ext e⟩
  let F : X →ₗ[Λᵐᵒᵖ] V := {
    toFun x := ⟨f x,grade x,cycle x⟩
    map_add' a b := Subtype.ext (map_add f a b)
    map_smul' b a := Subtype.ext (lin a (unop b)) }
  obtain ⟨G,hG⟩ := Module.projective_lifting_property δ F onto
  let φ := U.subtype.comp G
  exact ⟨φ.restrictScalars k,fun x b => map_smul φ (op b) x,
    fun x => (G x).property,fun x => congrArg Subtype.val (LinearMap.congr_fun hG x)⟩

#print axioms lift
end HigherReconstruction.PeifferBar.NCCR.Ord

