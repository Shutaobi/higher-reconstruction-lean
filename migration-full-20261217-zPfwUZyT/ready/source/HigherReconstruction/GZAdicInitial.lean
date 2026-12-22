import HigherReconstruction.GZAdicTopology
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
open CompletedBarFiniteAdic CompletedBarAdicTower
open scoped Classical
universe u
variable (k R A : Type u) [Field k] [CommRing R] [Algebra k R]
    [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R A]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
variable {V : Type u} [Fintype V] (e : V → A)

local notation "𝓂" => IsLocalRing.maximalIdeal R

omit [Algebra k R] [IsScalarTower k R A] [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
theorem split_vertex (total : ∑ i, e i = 1)
    (idem : ∀ i, e i * e i = e i) (orth : ∀ i j, i ≠ j → e i * e j = 0)
    (i : V) : splitIn (k:=k) e total idem orth (Pi.single i 1) = e i := by
  change (∑ j, (Pi.single i (1:k) : V → k) j • e j) = e i
  simp [Pi.single_apply]

omit [Algebra k R] [IsScalarTower k R A] [IsNoetherianRing R] [Module.Finite R A] [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
omit [Fintype V] in
theorem continuous_augmentation (s : SplitFirstJet (k:=k) 𝓂 e) :
    @Continuous _ _ (PCTensor.adicBasis 𝓂 A).topology ⊥ (augmentation 𝓂 s) := by
  apply continuous_def.mpr
  intro U _ x hx
  refine ⟨1,fun y hy => ?_⟩
  have h : actualReduction k R A 𝓂 1 (y-x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [map_sub,sub_eq_zero] at h
  change s.read (actualReduction k R A 𝓂 1 y) ∈ U
  rw [h]
  exact hx

/-- The initial PCAlgc data, including the actual identifications of lifts.
This statement does not build or name any deleted/derived quotient. -/
theorem initial (s : SplitFirstJet (k:=k) 𝓂 e) (total : ∑ i, e i = 1)
    (idem : ∀ i, e i * e i = e i) (orth : ∀ i j, i ≠ j → e i * e j = 0) :
    IsAdicComplete 𝓂 A ∧ (∀ n, FiniteDimensional k (actualJet R A 𝓂 n)) ∧
      (PCTensor.adicBasis 𝓂 A).topology = (radBasis R A).topology ∧
      ∃ (i : (V → k) →ₐ[k] A) (π : A →ₐ[k] (V → k)),
        Function.LeftInverse π i ∧ RingHom.ker π.toRingHom = radical A ∧
          (∀ v, i (Pi.single v 1) = e v) ∧
          @Continuous _ _ (PCTensor.adicBasis 𝓂 A).topology ⊥ π := by
  letI : IsAdicComplete 𝓂 A := finite_complete 𝓂 A (IsLocalRing.maximalIdeal_le_jacobson _)
  exact ⟨inferInstance,actual_finite k R A 𝓂,same_topology k R A,
    splitIn e total idem orth,augmentation 𝓂 s,marked_section 𝓂 s total idem orth,
    aug_radical 𝓂 s,split_vertex k A e total idem orth,continuous_augmentation k R A e s⟩

#print axioms initial
end HigherReconstruction.PCDual.GZ.AdicRadical

