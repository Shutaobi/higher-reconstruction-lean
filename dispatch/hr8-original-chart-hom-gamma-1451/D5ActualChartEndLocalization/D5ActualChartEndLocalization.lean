import HigherReconstruction.D5GeoCompletedChartEndomorphism
import Mathlib.RingTheory.Localization.BaseChange

/-! Localize the endomorphisms of the actual finite-projective chart module.
The comparison to the restricted section module is an explicit linear
equivalence. The actual restriction, if it has the required readback on
original sections, is forced to be this map. No global End is replaced. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u

variable {T D V V' : Type u} [CommRing T] [CommRing D] [Algebra T D]
  [AddCommGroup V] [Module T V] [Module.Finite T V] [Module.Projective T V]
  [AddCommGroup V'] [Module D V']
  [Module T (Module.End D V')] [IsScalarTower T D (Module.End D V')]

private def nativeEndTensorLattice : Module.End T V →ₗ[T] D ⊗[T] Module.End T V :=
  TensorProduct.mk T D (Module.End T V) 1

def nativeEndRestrictionComparison (e : D ⊗[T] V ≃ₗ[D] V') :
    (D ⊗[T] Module.End T V) ≃ₗ[T] Module.End D V' :=
  ((projectiveEnd T D V).toLinearEquiv.trans (e.arrowCongr e)).restrictScalars T

def nativeEndRestriction (e : D ⊗[T] V ≃ₗ[D] V') :
    Module.End T V →ₗ[T] Module.End D V' :=
  (nativeEndRestrictionComparison e).toLinearMap.comp (nativeEndTensorLattice (T:=T) (D:=D) (V:=V))

theorem nativeEndRestriction_apply (e : D ⊗[T] V ≃ₗ[D] V')
    (f : Module.End T V) (v : V) :
    nativeEndRestriction e f (e ((1:D) ⊗ₜ[T] v)) =
      e ((1:D) ⊗ₜ[T] f v) := by
  change e (projectiveEnd T D V ((1:D) ⊗ₜ[T] f)
    (e.symm (e ((1:D) ⊗ₜ[T] v)))) = _
  rw [e.symm_apply_apply,projectiveEnd_original,LinearMap.baseChange_tmul]

/-- A map compatible with genuine restriction on the original sections
agrees on all localized sections, not just on a chosen basis. -/
theorem nativeEndRestriction_unique (e : D ⊗[T] V ≃ₗ[D] V')
    (f : Module.End T V) (g : Module.End D V')
    (readback : ∀ v : V, g (e ((1:D) ⊗ₜ[T] v)) = e ((1:D) ⊗ₜ[T] f v)) :
    g = nativeEndRestriction e f := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add,h₁,h₂]
  | tmul a v =>
    have h : (a ⊗ₜ[T] v : D ⊗[T] V) = a • ((1:D) ⊗ₜ[T] v) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    simp only [h,map_smul,readback,nativeEndRestriction_apply]

variable (S : Submonoid T) [IsLocalization S D]

theorem nativeEndRestriction_localized (e : D ⊗[T] V ≃ₗ[D] V') :
    IsLocalizedModule S (nativeEndRestriction e) := by
  let i := nativeEndTensorLattice (T:=T) (D:=D) (V:=V)
  haveI : IsLocalizedModule S i := by
    change IsLocalizedModule S (TensorProduct.mk T D (Module.End T V) 1)
    infer_instance
  let E := nativeEndRestrictionComparison e
  constructor
  · intro s
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun z : Module.End D V' => (s:T) • z)
    simp_rw [← IsScalarTower.algebraMap_smul D (s:T)]
    exact (IsLocalization.map_units D s).smul_bijective
  · intro z
    obtain ⟨⟨f,s⟩,h⟩ := IsLocalizedModule.surj S i (E.symm z)
    change (s:T) • E.symm z = i f at h
    have h' := congrArg E h
    rw [map_smul,E.apply_symm_apply] at h'
    exact ⟨⟨f,s⟩,h'⟩
  · intro f g h
    have h' : i f = i g := E.injective h
    exact (IsLocalizedModule.eq_iff_exists S i).mp h'

theorem originalChartEndRestriction_localized (e : D ⊗[T] V ≃ₗ[D] V')
    (res : Module.End T V →ₗ[T] Module.End D V')
    (readback : ∀ (f : Module.End T V) (v : V),
      res f (e ((1:D) ⊗ₜ[T] v)) = e ((1:D) ⊗ₜ[T] f v)) :
    IsLocalizedModule S res := by
  have eq : res = nativeEndRestriction e := by
    apply LinearMap.ext
    intro f
    exact nativeEndRestriction_unique e f (res f) (readback f)
  rw [eq]
  exact nativeEndRestriction_localized S e

#print axioms nativeEndRestriction_apply
#print axioms nativeEndRestriction_unique
#print axioms nativeEndRestriction_localized
#print axioms originalChartEndRestriction_localized
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
