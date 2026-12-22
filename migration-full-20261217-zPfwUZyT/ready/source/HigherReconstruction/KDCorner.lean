import HigherReconstruction.HHPeriodSummand
import HigherReconstruction.KCMove
import HigherReconstruction.PeifferExactImage
import HigherReconstruction.PeifferStableMap

/-! Delete the actual free module, including the literal clipping of the degree-zero action. -/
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

variable {X Y : Type u} [AddCommGroup X] [Module T X] [Module.Finite T X]
    [AddCommGroup Y] [Module T Y] [Module.Finite T Y]

def equivImage (e : X ≃ₗ[T] Y) : D.Iso (Γ X) (Γ Y) 0 where
  hom := F.map e.toLinearMap
  inv := F.map e.symm.toLinearMap
  grade := F.grade _
  cog := by rw [neg_zero];exact F.grade _
  left := by
    rw [F.comp,show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext e.symm_apply_apply,F.identity]
  right := by
    rw [F.comp,show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext e.apply_symm_apply,F.identity]

variable (M)
include free in
theorem free_idempotent : F.map (C T M).e = 0 := by
  change F.map ((LinearMap.inl T T M).comp (LinearMap.fst T T M)) = 0
  rw [←F.comp,D.to_zero free (F.map (LinearMap.fst T T M)),D.zero_mul]

def omitFree : D.Iso (Γ (T × M)) (Γ M) 0 where
  hom := F.map (LinearMap.snd T T M)
  inv := F.map (LinearMap.inr T T M)
  grade := F.grade _
  cog := by rw [neg_zero];exact F.grade _
  left := by
    rw [F.comp]
    change F.map (push (1 : Module.End T M)) = _
    rw [push_one,map_sub,F.free_idempotent M free,sub_zero]
    exact F.identity _
  right := (F.comp _ _).trans (F.identity M)

variable {M}
theorem omit_action (a : Module.End T (T × M)) :
    ((F.omitFree M free).transport 0 ⟨F.map a,F.grade a⟩).val = F.map (clip a) := by
  change D.mul (D.mul (F.map (LinearMap.inr T T M)) (F.map a))
    (F.map (LinearMap.snd T T M)) = _
  rw [F.comp,F.comp];rfl

variable [Enriched k D] (B : DG k D)
include free in
theorem free_homotopy :
    ∃ s ∈ B.chain.raw.W (Γ T) (Γ T) (-1), B.chain.d (Γ T) (Γ T) s = B.chain.raw.one (Γ T) :=
  Interval.contractible B (Γ T) free

#print axioms equivImage
#print axioms omitFree
#print axioms omit_action
#print axioms free_homotopy

end HigherReconstruction.FiniteQuotient.ExactImage
