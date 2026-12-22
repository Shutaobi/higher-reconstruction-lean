import HigherReconstruction.HR67GZOriginalFirstLengthFactorization
import HigherReconstruction.HR67OriginalRawChosenFirstLengthCut
import HigherReconstruction.HR67OriginalRawChosenZeroArrayValue
import HigherReconstruction.HR67OriginalRawChosenZeroArrayAugment
import HigherReconstruction.HR67OriginalEndRadicalSquareProduct
import HigherReconstruction.GZEndAugmented

/-! The exact length-one cut of the same chosen original F has kernel
the square of the actual Jacobson radical of its original End algebra.
The augmentation used in the final read is the one proved on every
original degree-zero series. No cyclic pairing or normalized basis
is assumed. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser PCDual.GZ.AdicRadical
open scoped BigOperators Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] [Fintype J]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))
  (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)

local notation "Λ" => Module.End R (R × M)
local notation "V₀" => (ZeroArray k (PCDual.GZ.gamma q))
local notation "len₀" => (pathLength (q:=PCDual.GZ.gamma q))
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)
local notation "ψ" => (originalRawChosenZeroArrayValue E F)
local notation "cut₁" => (originalRawChosenFirstLengthCut E W normal rev timeRows F)

theorem originalRawChosenFirstLengthCut_value (x : V₀) :
    cut₁ (ψ x) = JetQuotient.cut len₀ 1 x := by
  rw [originalRawChosenZeroArrayValue_read E F x]
  let z := nativeGZZeroCycle E x
  have hz : degreeProjection 0 (chart.values z.val) = x := nativeGZZeroCycle_read E x
  have h := originalRawChosenFirstLengthCut_class E W normal rev timeRows F z
  rw [hz] at h
  exact h

variable {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

/-- Pointwise kernel equality for the original length-one cut. -/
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
    have hx : JetQuotient.cut len₀ 1 x = 0 :=
      (originalRawChosenFirstLengthCut_value E W normal rev timeRows F x).symm.trans hz
    obtain ⟨f,g,hf,hg,h⟩ := originalNativeFirstLengthCut_factorization x hx
    rw [h,map_sum,originalEndRadicalSquare_eq_mul R M]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [originalRawChosenZeroArrayValue_mul E F]
    exact Ideal.mul_mem_mul ((ht (f j)).mpr (hf j)) ((ht (g j)).mpr (hg j))
  · intro hz
    rw [originalEndRadicalSquare_eq_mul R M] at hz
    refine Submodule.mul_induction_on (R:=Λ) (M:=radical Λ) (N:=radical Λ)
      (C:=fun z : Λ => cut₁ z = 0) hz ?_ ?_
    · intro u hu v hv
      obtain ⟨x,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F u
      obtain ⟨y,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F v
      rw [← originalRawChosenZeroArrayValue_mul E F,
        originalRawChosenFirstLengthCut_value E W normal rev timeRows F]
      exact originalNativeZeroMul_firstLength_zero 1 1 (by decide)
        (originalNativeZeroAugment_floor ((ht x).mp hu))
        (originalNativeZeroAugment_floor ((ht y).mp hv))
    · intro u v hu hv
      rw [map_add,hu,hv,add_zero]

include D in
/-- The augmentation square here is the checked one of this actual F,
not an additional premise on the first-length cut. -/
theorem originalRawChosenFirstLengthCut_zero_iff_radicalSquare_actual (z : Λ) :
    cut₁ z = 0 ↔ z ∈ (radical Λ)^2 :=
  originalRawChosenFirstLengthCut_zero_iff_radicalSquare E W normal rev timeRows F D
    (originalRawChosenZeroArrayValue_augment_fromPCEmpty D E F) z

#print axioms originalRawChosenFirstLengthCut_value
#print axioms originalRawChosenFirstLengthCut_zero_iff_radicalSquare
#print axioms originalRawChosenFirstLengthCut_zero_iff_radicalSquare_actual
end HigherReconstruction.FiniteQuotient.Recognition
end
