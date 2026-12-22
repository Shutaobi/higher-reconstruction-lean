import HigherReconstruction.FANakayama
import HigherReconstruction.FAExtend

/-!
# Extending functionals into the actual residue field forces splitting
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]


variable [IsLocalRing R]

theorem free_projective [Module.Finite R M] [Module.Projective R M] : Module.Free R M := by
  obtain ⟨n,f,g,_,_,h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)
  apply frame_free (Finset.univ : Finset (ULift.{u} (Fin n))) M
    (fun j => (LinearMap.proj (e j)).comp g) (fun j => f (Pi.single (e j) 1))
  intro x
  rw [e.sum_comp (fun j => (LinearMap.proj j).comp g x • f (Pi.single j 1))]
  calc
    _ = f (∑ j, Pi.single j (g x j)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [LinearMap.comp_apply,LinearMap.proj_apply,←map_smul]
      apply congrArg f
      funext l
      simp only [Pi.smul_apply,Pi.single_apply,smul_eq_mul]
      split <;> simp
    _ = x := by rw [Finset.univ_sum_single]; exact LinearMap.congr_fun h _

namespace Slice
variable (e : Slice R N F M)

theorem fibre_extension [Module.Finite R N] (h : e.Extends (R ⧸ maximalIdeal R)) :
    e.Extends (fibre R N) := by
  letI := Ideal.Quotient.field (maximalIdeal R)
  letI := Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) (fibre R N)
  let b := Module.Free.chooseBasis (R ⧸ maximalIdeal R) (fibre R N)
  let l := b.equivFun.restrictScalars R
  intro v
  choose a ha using fun i => h ((LinearMap.proj i).comp (l.toLinearMap.comp v))
  refine ⟨l.symm.toLinearMap.comp (LinearMap.pi a),fun x => ?_⟩
  have t : LinearMap.pi a (e.i x) = l (v x) := funext fun i => ha i x
  rw [LinearMap.comp_apply,t]
  exact l.symm_apply_apply _

variable [Module.Projective R F] [Module.Finite R N] [IsNoetherianRing R]

theorem retract (h : e.Extends (R ⧸ maximalIdeal R)) :
    ∃ r : F →ₗ[R] N, ∀ x, r (e.i x) = x := by
  obtain ⟨b,hb⟩ := e.fibre_extension h (close R N)
  obtain ⟨l,hl⟩ := Module.projective_lifting_property (close R N) b
    (Submodule.mkQ_surjective _)
  have inv := auto_mod (l.comp e.i) (fun x => by
    rw [LinearMap.comp_apply]
    exact (LinearMap.congr_fun hl _).trans (hb x))
  let u := LinearEquiv.ofBijective _ inv
  exact ⟨u.symm.toLinearMap.comp l,fun x => u.symm_apply_apply x⟩

theorem free [Module.Finite R M] (h : e.Extends (R ⧸ maximalIdeal R)) : Module.Free R M := by
  obtain ⟨r,hr⟩ := e.retract h
  obtain ⟨j,hj⟩ := e.descend (LinearMap.id - e.i.comp r) (fun n => by
    rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hr,sub_self])
  have hjp : e.p.comp j = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.onto y
    rw [LinearMap.comp_apply,hj,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_sub,e.zero,sub_zero,LinearMap.id_apply]
  letI := Module.Projective.of_split j e.p hjp
  exact free_projective

#print axioms fibre_extension
#print axioms free
end Slice
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

