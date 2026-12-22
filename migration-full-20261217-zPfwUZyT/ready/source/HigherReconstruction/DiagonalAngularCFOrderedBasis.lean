import HigherReconstruction.OddRoofPolyOrdered
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend.Scalar
open HigherReconstruction HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial

open Weight.CellLink (vector joint joint_eq vector_slot vector_unit straight)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 45000
universe z
variable {k h I : Type} [Field k] [Field h] [Fintype I] [DecidableEq I] [CharZero k] [CharZero h]
variable (o : Weight.Labels I)

theorem vector_ind : LinearIndependent k (vector o k) := by
  have d := (joint o k).linearIndependent.comp (fun b : Finset I => ((0 : ℤ), b))
    (fun a b H => congrArg Prod.snd H)
  have H : ((joint o k) : ℤ × Finset I → Exterior k I) ∘
      (fun T => ((0:ℤ),T)) = vector o k := by
    funext T
    change joint o k (0,T) = _
    rw [joint_eq,show period k 0 = 1 from rfl,one_smul]
  rw [← H]
  exact d

def palette : Palette k I where
  S := Set.range (vector o k)
  ind := by
    let e := Equiv.ofInjective _ ((vector_ind (k:=k) o).injective)
    have he : vector o k ∘ e.symm = (id ∘ Subtype.val : ↑(Set.range (vector o k)) → Exterior k I) := by
      funext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    change LinearIndependent k (id ∘ Subtype.val : ↑(Set.range (vector o k)) → Exterior k I)
    rw [← he]
    exact (vector_ind (k:=k) o).comp e.symm e.symm.injective
  unit := ⟨∅,vector_unit o⟩
  word := by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩
  span := by
    rintro _ ⟨l,rfl⟩
    by_cases e : Unary.wedge k l = 0
    · rw [e]; exact Submodule.zero_mem _
    · rcases straight o e with e'|e'
      · rw [e']; exact Submodule.subset_span (Set.mem_range_self _)
      · rw [e']; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self _))

def selectedLabels : Finset I ≃ (palette (k:=k) o).S :=
  Equiv.ofInjective _ ((vector_ind (k:=k) o).injective)

theorem selected_val (T : Finset I) :
    ((selectedLabels (k:=k) o T).val : Exterior k I) = vector o k T := rfl

theorem selected_size (T : Finset I) :
    (palette (k:=k) o).size (selectedLabels o T) = T.card := by
  let P := palette (k:=k) o
  let i := selectedLabels (k:=k) o T
  have H := (evenLayers k I).project_slice T.card (b:=P.size i) (x:=i.val) (P.order i)
  have H' := (evenLayers k I).project_slice T.card (b:=T.card) (x:=i.val) (vector_slot o T)
  rw [if_pos rfl] at H'
  by_contra e
  rw [if_neg e,H'] at H
  exact ((joint o k).ne_zero (0,T)) (by simpa only [joint_eq,(show period k 0 = 1 from rfl),one_smul] using H)

#print axioms vector_ind
#print axioms selected_size
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend.Scalar
end
