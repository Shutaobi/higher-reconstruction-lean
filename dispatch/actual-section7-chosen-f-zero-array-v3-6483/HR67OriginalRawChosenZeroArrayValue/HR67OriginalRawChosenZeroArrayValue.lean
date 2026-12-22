import HigherReconstruction.HR67OriginalRawChosenHZeroEquiv

/-! The full degree-zero series map induced by the original chosen F,
before reducing the original End ring modulo any ideal. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical
variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "V₀" => (ZeroArray k (PCDual.GZ.gamma q))
local notation "T" => (Dual k (Test k (Option Unit) (Letter (Option Unit) J) (PCDual.GZ.gamma q)))
variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom
  (Raw.forget (E.differential.pc none)).data)

def originalRawChosenZeroArrayValue : V₀ →ₗ[k] Module.End R (R × M) :=
  (originalRawChosenHZeroEquiv E F).toLinearMap.comp (boundariesZero E).mkQ

theorem originalRawChosenZeroArrayValue_surjective :
    Function.Surjective (originalRawChosenZeroArrayValue E F) :=
  (originalRawChosenHZeroEquiv E F).surjective.comp (boundariesZero E).mkQ_surjective

theorem originalRawChosenZeroArrayValue_read (x : V₀) :
    originalRawChosenZeroArrayValue E F x =
      (Canonical.presentation R ((Standard.C R M).data k)).E.symm
        (F.f.f (chart.values.symm (extendLinear 0 x))) := by
  let z := nativeGZZeroCycle E x
  have hz : degreeProjection 0 (chart.values z.val) = x := nativeGZZeroCycle_read E x
  have h := originalRawChosenHZeroEquiv_class E F z
  rw [hz] at h
  exact h

private theorem originalRawChosenEndRead_convolution (x y : T) :
    (Canonical.presentation R ((Standard.C R M).data k)).E.symm (F.f.f (convolution x y)) =
      (Canonical.presentation R ((Standard.C R M).data k)).E.symm (F.f.f x) *
        (Canonical.presentation R ((Standard.C R M).data k)).E.symm (F.f.f y) := by
  let P := Canonical.presentation R ((Standard.C R M).data k)
  let S := Canonical.start R ((Standard.C R M).data k)
  have hprod : F.f.f (convolution x y) =
      S.data.pointed.mul (F.f.f x) (F.f.f y) := by
    have h := F.mult x y
    change F.f.f ((E.differential.algebra none).pointed.mul x y) =
      S.data.pointed.mul (F.f.f x) (F.f.f y) at h
    have hsource : (E.differential.algebra none).pointed.mul x y = convolution x y :=
      AlgebraData.mul_eq (E.differential.algebra none) x y
    exact (congrArg F.f.f hsource).symm.trans h
  apply P.E.injective
  calc
    _ = F.f.f (convolution x y) := P.E.apply_symm_apply _
    _ = S.data.pointed.mul (F.f.f x) (F.f.f y) := hprod
    _ = _ := by rw [P.mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem originalRawChosenZeroArrayValue_mul (x y : V₀) :
    originalRawChosenZeroArrayValue E F (zeroMul x y) =
      originalRawChosenZeroArrayValue E F x * originalRawChosenZeroArrayValue E F y := by
  let v : T := chart.values.symm (extendLinear 0 x)
  let w : T := chart.values.symm (extendLinear 0 y)
  have h : chart.values.symm (extendLinear 0 (zeroMul x y)) = convolution v w := by
    apply (chart (k:=k) (q:=PCDual.GZ.gamma q)).values.injective
    simp only [v,w,CoefficientDifferential.coeff_mul,LinearEquiv.apply_symm_apply,extend_mul]
  rw [originalRawChosenZeroArrayValue_read E F (zeroMul x y),h,
    originalRawChosenZeroArrayValue_read E F x,originalRawChosenZeroArrayValue_read E F y]
  exact originalRawChosenEndRead_convolution E F v w

#print axioms originalRawChosenZeroArrayValue_surjective
#print axioms originalRawChosenZeroArrayValue_read
#print axioms originalRawChosenZeroArrayValue_mul
end HigherReconstruction.FiniteQuotient.Recognition
end
