import HigherReconstruction.DiagonalBRTVAffineSplitThreeColumn31
import Mathlib.Algebra.Module.Projective

/-! Actual exact triples with projective third column give the split
row operators used in the affine absolute/MF comparison. The total
curved contraction is then constructive for the indicated sum D. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe u v
variable {R : Type u} [CommRing R] {A B C : Type v}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] [Module.Projective R C]

theorem epAffineExactRow_split31 (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (he : LinearMap.range i = LinearMap.ker p) :
    ∃ (r : B →ₗ[R] A) (j : C →ₗ[R] B),
      r.comp i = LinearMap.id ∧ i.comp r + j.comp p = LinearMap.id ∧ p.comp j = LinearMap.id := by
  obtain ⟨j,hj⟩ := Module.projective_lifting_property p (LinearMap.id : C →ₗ[R] C) hp
  let z : B →ₗ[R] B := LinearMap.id - j.comp p
  have hz : ∀ x, z x ∈ LinearMap.range i := by
    intro x
    rw [he]
    change p (x - j (p x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hj, LinearMap.id_apply, sub_self]
  let i₀ := LinearEquiv.ofInjective i hi
  let r : B →ₗ[R] A := i₀.symm.toLinearMap.comp (z.codRestrict (LinearMap.range i) hz)
  have hir : i.comp r = z := by
    apply LinearMap.ext
    intro x
    change (i₀ (i₀.symm ⟨z x,hz x⟩)).val = z x
    exact congrArg Subtype.val (i₀.apply_symm_apply ⟨z x,hz x⟩)
  have hpi (x : A) : p (i x) = 0 := by
    change i x ∈ LinearMap.ker p
    rw [← he]
    exact ⟨x,rfl⟩
  refine ⟨r,j,?_,?_,hj⟩
  · apply LinearMap.ext
    intro x
    apply hi
    have h := LinearMap.congr_fun hir (i x)
    change i (r (i x)) = i x - j (p (i x)) at h
    rwa [hpi x,map_zero,sub_zero] at h
  · rw [hir]
    exact sub_add_cancel _ _

theorem epAffineExactThreeColumn_contracts31 (f : R) (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (he : LinearMap.range i = LinearMap.ker p)
    (u : Module.End R A) (v : Module.End R B) (w : Module.End R C)
    (hcurv : let D := epRaiseColumns31 i p + epDiagonalColumns31 u v w
             D*D = f • 1) :
    let D := epRaiseColumns31 i p + epDiagonalColumns31 u v w
    ∃ H : Module.End R (A × B × C), D*H + H*D = 1 := by
  obtain ⟨r,j,hA,hB,hC⟩ := epAffineExactRow_split31 i p hi hp he
  exact epAffineSplitThreeColumn_contracts31 f i p r j u v w hA hB hC hcurv

#print axioms epAffineExactRow_split31
#print axioms epAffineExactThreeColumn_contracts31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
