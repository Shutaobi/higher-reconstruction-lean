import HigherReconstruction.CompletedPureKoszul
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The pure diagonal Koszul augmentation induces an actual homology iso

The source is cycles modulo boundaries of the constructed single
square-zero exterior contraction, not a type of hypothetical homology.
The map on representatives is exactly degree-zero augmentation.
-/

namespace HigherReconstruction.KoszulAugmentedHomology

open CompletedDiagonalOperators KoszulExteriorCone

noncomputable section
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

abbrev cycles (a : Module.Dual R V) : Submodule R (Ext R V) :=
  LinearMap.ker (contract a)

def intoCycles (a : Module.Dual R V) : Ext R V →ₗ[R] cycles a :=
  (contract a).codRestrict (cycles a) (fun x ↦ CliffordAlgebra.contractLeft_contractLeft a x)

def boundaries (a : Module.Dual R V) : Submodule R (cycles a) :=
  LinearMap.range (intoCycles a)

def quotientAug (A : Ideal R) : Ext R V →ₗ[R] (R ⧸ A) :=
  (A : Submodule R R).mkQ.comp aug.toLinearMap

def cycleAug (a : Module.Dual R V) (A : Ideal R) : cycles a →ₗ[R] (R ⧸ A) :=
  (quotientAug A).comp (cycles a).subtype

@[simp] theorem quotientAug_apply (A : Ideal R) (x : Ext R V) :
    quotientAug A x = Ideal.Quotient.mk A (aug x) := rfl

@[simp] theorem cycleAug_apply (a : Module.Dual R V) (A : Ideal R) (x : cycles a) :
    cycleAug a A x = Ideal.Quotient.mk A (aug (x : Ext R V)) := rfl

theorem augment_chain (a : Module.Dual R V) (A : Ideal R) (h : ExactIn a A) (x : Ext R V) :
    quotientAug A (contract a x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h.boundaries x)

/-- An augmentation-kernel cycle has its primitive in the same
kernel, by removing the primitive's scalar augmentation. -/
theorem augment_kernel_acyclic (a : Module.Dual R V) (A : Ideal R) (h : ExactIn a A)
    (x : Ext R V) (hx : contract a x = 0) (hq : quotientAug A x = 0) :
    ∃ y, quotientAug A y = 0 ∧ contract a y = x := by
  have hm : aug x ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp hq
  obtain ⟨y, hy⟩ := h.lift_cycle x hx hm
  let z : Ext R V := algebraMap R (Ext R V) (aug y)
  have hz : aug z = aug y := aug.commutes _
  have hdz : contract a z = 0 :=
    CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm R V) a _
  refine ⟨y - z, ?_, ?_⟩
  · rw [quotientAug_apply, map_sub, hz, sub_self, map_zero]
  · rw [map_sub, hy, hdz, sub_zero]

theorem cycleAug_surjective (a : Module.Dual R V) (A : Ideal R) :
    Function.Surjective (cycleAug a A) := by
  intro x
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  let u : cycles a := ⟨algebraMap R (Ext R V) t,
    CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm R V) a t⟩
  refine ⟨u, ?_⟩
  rw [cycleAug_apply]
  change Ideal.Quotient.mk A (aug (algebraMap R (Ext R V) t)) = _
  rw [AlgHom.commutes]
  rfl

theorem cycleAug_ker (a : Module.Dual R V) (A : Ideal R) (h : ExactIn a A) :
    LinearMap.ker (cycleAug a A) = boundaries a := by
  apply le_antisymm
  · intro x hx
    have hzero : Ideal.Quotient.mk A (aug (x : Ext R V)) = 0 := hx
    obtain ⟨y, hy⟩ := h.lift_cycle x x.property (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    exact ⟨y, Subtype.ext hy⟩
  · rintro x ⟨y, rfl⟩
    exact augment_chain a A h y

def homologyIso (a : Module.Dual R V) (A : Ideal R) (h : ExactIn a A) :
    ((cycles a) ⧸ boundaries a) ≃ₗ[R] (R ⧸ A) :=
  (Submodule.quotEquivOfEq _ _ (cycleAug_ker a A h).symm).trans
    ((cycleAug a A).quotKerEquivOfSurjective (cycleAug_surjective a A))

@[simp] theorem homologyIso_mk (a : Module.Dual R V) (A : Ideal R) (h : ExactIn a A)
    (x : cycles a) :
    homologyIso a A h (Submodule.Quotient.mk x) = Ideal.Quotient.mk A (aug (x : Ext R V)) := rfl

@[simp] theorem aug_sign (x : Ext R V) : aug (KoszulWick.sign x) = aug x := by
  have h : (aug (R := R) (V := V)).comp KoszulWick.sign = aug := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change aug (KoszulWick.sign (ExteriorAlgebra.ι R v)) = aug (ExteriorAlgebra.ι R v)
    rw [CliffordAlgebra.involute_ι, map_neg, aug_ι, neg_zero]
  exact AlgHom.congr_fun h x

def cycleParity (a : Module.Dual R V) (x : cycles a) : cycles a :=
  ⟨KoszulWick.sign (x : Ext R V), by
    change KoszulWick.c a (KoszulWick.sign (x : Ext R V)) = 0
    rw [KoszulWick.odd_sign, show KoszulWick.c a (x : Ext R V) = 0 from x.property,
      map_zero, neg_zero]⟩

theorem homologyIso_parity (a : Module.Dual R V) (A : Ideal R) (h : ExactIn a A)
    (x : cycles a) :
    homologyIso a A h (Submodule.Quotient.mk (cycleParity a x)) =
      homologyIso a A h (Submodule.Quotient.mk x) := by
  rw [homologyIso_mk, homologyIso_mk]
  change Ideal.Quotient.mk A (aug (KoszulWick.sign (x : Ext R V))) = _
  rw [aug_sign]

section Actual

open CompletedDiagonalFormal CompletedDiagonalSpecialization CompletedPureKoszul

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- Pure Koszul (aTuple) only. No corrected generator weights are included. -/
def actualPureKoszulHomology :
    ((cycles (aDot (k := k) (I := I))) ⧸ boundaries aDot) ≃ₗ[S k I] (S k I ⧸ diagonalIdeal) :=
  homologyIso _ _ actual_pure_exact

@[simp] theorem actualPureKoszulHomology_mk (x : cycles (aDot (k := k) (I := I))) :
    actualPureKoszulHomology (k := k) (I := I) (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (diagonalIdeal (k := k) (I := I))
        (aug (x : Ext (S k I) (CompletedDiagonalFormal.V k I))) :=
  homologyIso_mk _ _ _ x

theorem actual_pure_kernel_acyclic (x : Ext (S k I) (CompletedDiagonalFormal.V k I))
    (hx : contract aDot x = 0) (hq : quotientAug diagonalIdeal x = 0) :
    ∃ y, quotientAug diagonalIdeal y = 0 ∧ contract aDot y = x :=
  augment_kernel_acyclic _ _ actual_pure_exact x hx hq

end Actual

#print axioms augment_chain
#print axioms actual_pure_kernel_acyclic
#print axioms cycleAug_ker
#print axioms homologyIso_mk
#print axioms homologyIso_parity
#print axioms actualPureKoszulHomology
#print axioms actualPureKoszulHomology_mk

end

end HigherReconstruction.KoszulAugmentedHomology

