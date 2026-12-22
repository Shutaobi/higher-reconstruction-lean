import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerCoeffRealizeOnly21

/-! Realizing the actual exact-length coefficient read does not change
the image of an original representative under its own quotient map.
This uses the already identified lower kernel, not a quotient view. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobLengthLayerRealizeNative_readMk21 (n : ℕ)
    (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerMk21 k u n
        (normalizedCobLengthExactCoeffRealizeNative21 (k:=k) u n
          (normalizedCobLengthCoefficientRead21 (k:=k) u n x)) =
      normalizedCobLengthLayerMk21 k u n x := by
  let f : normalizedCobLengthAtMost21 k u (n+1) →ₗ[k] normalizedCobExactCoefficients21 k u n :=
    normalizedCobLengthCoefficientRead21 (k:=k) u n
  let z : normalizedCobLengthAtMost21 k u (n+1) :=
    normalizedCobLengthExactCoeffRealizeNative21 (k:=k) u n (f x)
  have hf : f z = f x :=
    normalizedCobLengthExactCoeffRealizeNative_section21 (k:=k) u n (f x)
  have hker : z-x ∈ LinearMap.ker f :=
    LinearMap.mem_ker.mpr ((map_sub f z x).trans (sub_eq_zero.mpr hf))
  have he : LinearMap.ker f = normalizedCobLengthBelowInSucc21 k u n :=
    normalizedCobLengthCoefficientRead_ker21 (k:=k) u n
  have hlow : z-x ∈ normalizedCobLengthBelowInSucc21 k u n :=
    he ▸ hker
  exact normalizedCobLengthLayer_eq_of_sub_mem21 u n z x
    (show z.val-x.val ∈ normalizedCobLengthAtMost21 k u n from hlow)

#print axioms normalizedCobLengthLayerRealizeNative_readMk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
