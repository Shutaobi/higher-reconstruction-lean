import HigherReconstruction.FDWeak

/-!
# A kernel embedded after reduction by the maximal ideal extends all residue functionals
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S] (e : Slice S N F M)

abbrev mf (S M : Type u) [CommRing S] [IsLocalRing S] [AddCommGroup M] [Module S M] :=
  maximalIdeal S • (⊤ : Submodule S M)

theorem m_map (f : N →ₗ[S] F) : mf S N ≤ LinearMap.ker ((close S F).comp f) := by
  intro x h
  apply (Submodule.Quotient.mk_eq_zero (mf S F)).mpr
  exact Submodule.smul_induction_on (p:=fun x => f x ∈ mf S F) h
    (fun a ha z _ => by dsimp only;rw [map_smul];exact Submodule.smul_mem_smul ha Submodule.mem_top)
    (fun x y hx hy => by dsimp only;rw [map_add];exact Submodule.add_mem _ hx hy)

def tangent (f : N →ₗ[S] F) : fibre S N →ₗ[S ⧸ maximalIdeal S] fibre S F where
  toFun := (mf S N).liftQ ((close S F).comp f) (m_map f)
  map_add' := map_add _
  map_smul' := by
    intro a y
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    let b := (mf S N).liftQ ((close S F).comp f) (m_map f)
    exact (congrArg b (IsScalarTower.algebraMap_smul (S ⧸ maximalIdeal S) r y)).trans
        ((map_smul b r y).trans (IsScalarTower.algebraMap_smul (S ⧸ maximalIdeal S) r (b y)).symm)

theorem tangent_apply (f : N →ₗ[S] F) (n : N) :
    tangent f (close S N n) = close S F (f n) := rfl

theorem residue_ext (h : ∀ n, e.i n ∈ mf S F → n ∈ mf S N) :
    e.Extends (S ⧸ maximalIdeal S) := by
  intro v
  have hv : mf S N ≤ LinearMap.ker v := by
    intro x hx
    exact Submodule.smul_induction_on (p:=fun x => v x = 0) hx
      (fun a ha z _ => by
        dsimp only
        rw [map_smul,←IsScalarTower.algebraMap_smul (S ⧸ maximalIdeal S),
          show algebraMap S (S ⧸ maximalIdeal S) a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,
          zero_smul])
      (fun x y hx hy => by dsimp only at *;rw [map_add,hx,hy,add_zero])
  let l := (mf S N).liftQ v hv
  have hi : Function.Injective (tangent e.i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨n,rfl⟩ := (mf S N).mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (h n ((Submodule.Quotient.mk_eq_zero _).mp hy))
  letI := Ideal.Quotient.field (maximalIdeal S)
  obtain ⟨b,hb⟩ := (tangent e.i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨l.comp ((b.restrictScalars S).comp (close S F)),fun n => ?_⟩
  have he : b (tangent e.i (close S N n)) = close S N n := LinearMap.congr_fun hb _
  change l (b (close S F (e.i n))) = v n
  rw [←tangent_apply,he]
  rfl

#print axioms tangent
#print axioms residue_ext
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

