import HigherReconstruction.HR67GZOriginalFirstLengthFactorization
import HigherReconstruction.HR67OriginalRawChosenFirstLengthCut
import HigherReconstruction.HR67OriginalRawChosenZeroArrayValue
import HigherReconstruction.GZEndAugmented

/-! The exact first-length cut induced by the same chosen original F
has kernel (radical Λ)^2. The augmentation hypothesis is the literal
pre-deletion augmentation square on these same series and End. No
cyclic pairing, basis, or alternate model is used. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser PCDual.GZ.AdicRadical
open scoped BigOperators Classical
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)] [Fintype J]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
  (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)

local notation "Λ" => Module.End R (R × M)
local notation "X" => (C R M).data k
local notation "V₀" => (ZeroArray k (PCDual.GZ.gamma q))
variable (F : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget (E.differential.pc none)).data)
local notation "ψ" => (originalRawChosenZeroArrayValue E F)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)

theorem originalRawChosenFirstLengthCut_value (x : V₀) :
    cut₁ (ψ x) = JetQuotient.cut pathLength 1 x := by
  rw [originalRawChosenZeroArrayValue_read E F x]
  let z := nativeGZZeroCycle E x
  have hz : degreeProjection 0 (chart.values z.val) = x := nativeGZZeroCycle_read E x
  have h := originalRawChosenFirstLengthCut_class E W normal rev timeRows F z
  rw [hz] at h
  exact h

variable {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

/-- Pointwise form of the kernel equality, on the actual original Λ. -/
theorem originalRawChosenFirstLengthCut_zero_iff_radicalSquare
    (augment : ∀ x : V₀, D.π (ψ x) = originalNativeZeroAugment x) (z : Λ) :
    cut₁ z = 0 ↔ z ∈ (radical Λ)^2 := by
  have ht (x : V₀) : ψ x ∈ radical Λ ↔ originalNativeZeroAugment x = 0 := by
    rw [← D.kernel]
    change D.π (ψ x) = 0 ↔ _
    rw [augment x]
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F z
    have hx : JetQuotient.cut pathLength 1 x = 0 :=
      (originalRawChosenFirstLengthCut_value E W normal rev timeRows F x).symm.trans hz
    obtain ⟨f,g,hf,hg,h⟩ := originalNativeFirstLengthCut_factorization x hx
    rw [h,map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [originalRawChosenZeroArrayValue_mul,pow_two]
    exact Ideal.mul_mem_mul ((ht (f j)).mpr (hf j)) ((ht (g j)).mpr (hg j))
  · intro hz
    rw [pow_two] at hz
    refine Submodule.mul_induction_on (C:=fun z : Λ => cut₁ z = 0) hz ?_ ?_
    · intro u hu v hv
      obtain ⟨x,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F u
      obtain ⟨y,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F v
      rw [← originalRawChosenZeroArrayValue_mul E F, originalRawChosenFirstLengthCut_value]
      exact originalNativeZeroMul_firstLength_zero 1 1 (by decide)
        (originalNativeZeroAugment_floor ((ht x).mp hu))
        (originalNativeZeroAugment_floor ((ht y).mp hv))
    · intro u v hu hv
      rw [map_add,hu,hv,add_zero]

#print axioms originalRawChosenFirstLengthCut_value
#print axioms originalRawChosenFirstLengthCut_zero_iff_radicalSquare
end HigherReconstruction.FiniteQuotient.Recognition
end
