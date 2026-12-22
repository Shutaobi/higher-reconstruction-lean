import HigherReconstruction.KDCorner

/-! The actual Γ(Λe) and the left regular Λ-action using fixed right e-columns. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open Periodic Periodic.Cat Periodic.Cat.DG Standard HHPrimitive.COS
attribute [local instance] Cat.finite_prod
universe u v
set_option maxHeartbeats 1250000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 120000
variable {k T M : Type u} [Field k] [CommRing T]
  [AddCommGroup M] [Module T M] [Module.Finite T M]
  {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O}
  (F : ExactImage T D Γ) (free : D.IsZero (Γ T))

local notation "𝒱" => T × M
local notation "Λ" => Module.End T (T × M)
local notation "Λe" => Corner.cutE (C T M) (Module.End T (T × M))ᵐᵒᵖ
local notation "ε" => Corner.evalRegular (C T M)

theorem finiteColumn (T M : Type u) [CommRing T] [AddCommGroup M] [Module T M]
    [Module.Finite T M] :
    Module.Finite T ((C T M).cutE (Module.End T (T × M))ᵐᵒᵖ) :=
  Module.Finite.of_surjective (C T M).evalRegular.symm.toLinearMap
    (C T M).evalRegular.symm.surjective



def regularAction (a : Λ) : Module.End T (Λe) :=
  (ε).symm.toLinearMap.comp (a.comp (ε).toLinearMap)

omit [Module.Finite T M] in
theorem regularAction_unop (a : Λ) (z : Λe) :
    (regularAction a z).val.unop = a.comp z.val.unop := by
  have fixed : z.val.unop.comp (C T M).e = z.val.unop :=
    congrArg MulOpposite.unop (((C T M).cut_mem _).mp z.property)
  apply LinearMap.ext
  intro w
  change (C T M).p w • a (z.val.unop ((C T M).j 1)) = a (z.val.unop w)
  rw [(C T M).fixed_formula _ _ fixed w,map_smul]

variable {X Y : Type u} [AddCommGroup X] [Module T X] [Module.Finite T X]
    [AddCommGroup Y] [Module T Y] [Module.Finite T Y]

def degreeZero (a : Module.End T X) : D.W (Γ X) (Γ X) 0 := ⟨F.map a,F.grade a⟩

theorem equiv_action (e : X ≃ₗ[T] Y) (a : Module.End T Y) :
    (F.equivImage e).transport 0 (F.degreeZero (e.symm.toLinearMap.comp
      (a.comp e.toLinearMap))) = F.degreeZero a := by
  apply Subtype.ext
  change D.mul (D.mul (F.map e.symm.toLinearMap)
    (F.map (e.symm.toLinearMap.comp (a.comp e.toLinearMap))))
    (F.map e.toLinearMap) = F.map a
  rw [F.comp,F.comp]
  apply congrArg F.map
  apply LinearMap.ext
  intro w
  change e (e.symm (a (e (e.symm w)))) = a w
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def erase (e : X ≃ₗ[T] (T × M)) : D.Iso (Γ X) (Γ M) 0 :=
  (F.equivImage e).comp (F.omitFree M free) (zero_add 0)

def conjugated (e : X ≃ₗ[T] (T × M)) (a : Λ) : D.W (Γ X) (Γ X) 0 :=
  F.degreeZero (e.symm.toLinearMap.comp (a.comp e.toLinearMap))

theorem erase_action (e : X ≃ₗ[T] (T × M)) (a : Λ) :
    ((F.erase free e).transport 0 (F.conjugated e a)).val = F.map (clip a) := by
  rw [erase,Iso.transport_comp,conjugated,F.equiv_action]
  exact F.omit_action free a

#print axioms finiteColumn
#print axioms regularAction_unop
#print axioms erase_action
end HigherReconstruction.FiniteQuotient.ExactImage
