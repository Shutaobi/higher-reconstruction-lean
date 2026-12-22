import HigherReconstruction.GZEndAugmented
/-! # The same augmentation read on the original pseudocompact columns
Both maps below are obtained via the actual canonical coefficient equivalence.
They are not choices of an isomorphic augmented algebra or a different mark. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Joint PCDual.Ordinary
open scoped Classical BigOperators
universe u
variable {k R M V : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    {N : V → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {a : M ≃ₗ[R] ∀ i, N i}
    (D : EndAugmented (k:=k) a)
    (res : Function.Surjective (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R)))
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 9000

section Native
variable [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

def EndAugmented.pcSection : (Option V → k) →ₗ[k] (Canonical.start R ((C R M).data k)).space.E :=
  (Canonical.presentation R ((C R M).data k)).E.toLinearMap.comp D.i.toLinearMap

def EndAugmented.pcRead : (Canonical.start R ((C R M).data k)).space.E →ₗ[k] (Option V → k) :=
  D.π.toLinearMap.comp (Canonical.presentation R ((C R M).data k)).E.symm.toLinearMap

theorem EndAugmented.pc_section_law : Function.LeftInverse D.pcRead D.pcSection := by
  intro x
  change D.π ((Canonical.presentation R ((C R M).data k)).E.symm ((Canonical.presentation R ((C R M).data k)).E (D.i x))) = x
  rw [LinearEquiv.symm_apply_apply]
  exact D.section_law x

theorem EndAugmented.pc_free : D.pcSection (Pi.single none 1) = (Canonical.start R ((C R M).data k)).data.e := by
  change (Canonical.presentation R ((C R M).data k)).E (D.i (Pi.single none 1)) = (Canonical.start R ((C R M).data k)).data.e
  rw [D.free]
  exact (Canonical.presentation R ((C R M).data k)).vertex

theorem EndAugmented.pc_read_mul (x y : (Canonical.start R ((C R M).data k)).space.E) :
    D.pcRead ((Canonical.start R ((C R M).data k)).data.pointed.mul x y) = D.pcRead x * D.pcRead y := by
  obtain ⟨a,rfl⟩ := (Canonical.presentation R ((C R M).data k)).E.surjective x
  obtain ⟨b,rfl⟩ := (Canonical.presentation R ((C R M).data k)).E.surjective y
  change D.π ((Canonical.presentation R ((C R M).data k)).E.symm ((Canonical.start R ((C R M).data k)).data.pointed.mul ((Canonical.presentation R ((C R M).data k)).E a) ((Canonical.presentation R ((C R M).data k)).E b))) =
    D.π ((Canonical.presentation R ((C R M).data k)).E.symm ((Canonical.presentation R ((C R M).data k)).E a)) * D.π ((Canonical.presentation R ((C R M).data k)).E.symm ((Canonical.presentation R ((C R M).data k)).E b))
  rw [← (Canonical.presentation R ((C R M).data k)).mul]
  simp

theorem EndAugmented.pc_read_one : D.pcRead (Canonical.start R ((C R M).data k)).unit.one = 1 := by
  change D.π ((Canonical.presentation R ((C R M).data k)).E.symm (Canonical.start R ((C R M).data k)).unit.one) = 1
  rw [← (Canonical.presentation R ((C R M).data k)).one,LinearEquiv.symm_apply_apply,map_one]

theorem EndAugmented.pc_read_continuous :
    @Continuous _ _ (PCDual.weak k (Canonical.start R ((C R M).data k)).space.V) ⊥ D.pcRead := by
  letI := PCDual.weak k (Canonical.start R ((C R M).data k)).space.V
  letI : TopologicalSpace (Module.End R (R × M)) :=
    (PCTensor.adicBasis (IsLocalRing.maximalIdeal R) (Module.End R (R × M))).topology
  letI : TopologicalSpace (Option V → k) := ⊥
  exact D.continuous_π.comp (Canonical.presentation R ((C R M).data k)).inv

end Native

#print axioms EndAugmented.pc_section_law
#print axioms EndAugmented.pc_free
#print axioms EndAugmented.pc_read_mul
#print axioms EndAugmented.pc_read_continuous
end HigherReconstruction.FiniteQuotient.Recognition

