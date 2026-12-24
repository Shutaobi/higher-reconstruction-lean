import HigherReconstruction.PaperJoins.Sec031ActualAllSideStrictDRScalarPoints
import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneMarkedOldLinesEquiv
import HigherReconstruction.PaperJoins.Sec031TwoActualDRZeroOneArrowsReflectOriginalOddConnectedness

/-! The very same completed polynomial interval on every actual original
odd/fixed/even side. This supplies actual Model.lines and the original
strict R recognition, leaving the simplicial pi-zero theorem itself as
the explicitly named external input. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval
open DR.Simplicial
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}

theorem actualSideIntervalMixedFlip31 (P : Palette k I) (j : Side) (M : ℤ) :
    (actualSideOps31 P j M).IntervalMixedFlip31 := by
  intro m a b
  obtain ⟨x,rfl⟩ := (layer P j M 1 m).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (layer P j M 0 m).mkQ_surjective b
  change (Weight.χ k (-1) • IntervalQuotient.b P j M 0 1 m)
      (IntervalQuotient.cut P j M 0 m y) (IntervalQuotient.cut P j M 1 m x) =
    (Weight.χ k 0 • IntervalQuotient.b P j M 1 0 m)
      (IntervalQuotient.cut P j M 1 m x) (IntervalQuotient.cut P j M 0 m y)
  simp only [LinearMap.smul_apply,IntervalQuotient.cut_b]
  have e : IntervalQuotient.B P j M 0 1 y x =
      -(IntervalQuotient.B P j M 1 0 x y) := by
    apply Subtype.ext
    change (IntervalQuotient.B P j M 0 1 y x).val =
      -(IntervalQuotient.B P j M 1 0 x y).val
    rw [IntervalQuotient.B_val,IntervalQuotient.B_val]
    exact HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Forms.target_skew P j x.val y.val
  rw [e]
  change Weight.χ k (-1) • IntervalQuotient.cut P j M 1 m (-(IntervalQuotient.B P j M 1 0 x y)) =
    Weight.χ k 0 • IntervalQuotient.cut P j M 1 m (IntervalQuotient.B P j M 1 0 x y)
  rw [(IntervalQuotient.cut P j M 1 m).map_neg,
    show Weight.χ k (-1) = -1 by norm_num [Weight.χ],
    show Weight.χ k 0 = 1 by norm_num [Weight.χ],neg_one_smul,one_smul,neg_neg]

theorem actualSidePointWindowExact31 (u : DR.Vert P j M) (m : ℕ) :
    (actualSideOps31 P j M).nativePointWindow31 ((actualSidePoints31 P j M) u).val m =
      IntervalQuotient.cut P j M 1 m (DR.Hochschild.initial u) := by
  change (actualSideOps31 P j M).nativePointWindow31
    (actualSideScalarEquiv31 P j M (DR.Hochschild.initial u)) m = _
  rw [actualSideScalarEquiv_at31]
  change nativePointCutEquiv31 k _
    (IntervalQuotient.cut P j M 1 m (DR.Hochschild.initial u) ⊗ₜ[k] unitForm k 0) = _
  rw [nativePointCutPure31,asScalar_one _ rfl,one_smul]

def actualSideLines31 (u v : DR.Vert P j M) :
    DR.Hochschild.Omega u v ≃ (actualSideMC31 P j M).Arc
      ((actualSidePoints31 P j M) u) ((actualSidePoints31 P j M) v) := by
  let A := actualSideOps31 P j M
  let e : (DR.Hochschild.chain P j M 1 × DR.Hochschild.chain P j M 0) ≃ IntervalPair31 A :=
    Equiv.refl _
  let E : DR.Hochschild.Omega u v ≃ NativeOldIntervalRows31 A
      ((actualSidePoints31 P j M) u).val ((actualSidePoints31 P j M) v).val := by
    refine e.subtypeEquiv ?_
    intro q
    apply forall_congr'
    intro m
    rw [DR.Hochschild.level,actualSidePointWindowExact31,actualSidePointWindowExact31]
    have h10 : A.B 0 (-1) m = IntervalQuotient.b P j M 1 0 m := by
      change Weight.χ k 0 • IntervalQuotient.b P j M 1 0 m = _
      norm_num [Weight.χ]
    have h11 : A.B 0 0 m = IntervalQuotient.b P j M 1 1 m := by
      change Weight.χ k 0 • IntervalQuotient.b P j M 1 1 m = _
      norm_num [Weight.χ]
    rw [h10,h11]
    rfl
  exact E.trans (nativeActualArcOldLineEquiv31 A (actualSideIntervalMixedFlip31 P j M)
    ((actualSidePoints31 P j M) u) ((actualSidePoints31 P j M) v))

def actualSideModel31 (P : Palette k I) (j : Side) (M : ℤ) :
    Model (DR.arrays P j M) (actualSideMC31 P j M) :=
  hochschild (actualSidePoints31 P j M) (fun u v => actualSideLines31 u v)

/-- The actual strict map has its fully constructed genuine simplicial
arrow, points, lines and original vertex map. -/
def actualStrictRecognition31 (D₀ : DRData P j l M R) :
    ActualMCArrowRecognition31 (S:=DR.arrays P j M) (T:=DR.arrays P l M) (DR.straight D₀) :=
  ⟨actualSideMC31 P j M,actualSideMC31 P l M,actualSideModel31 P j M,actualSideModel31 P l M,
    actualSideStrictMCMap31 D₀,actualSideStrictVertex31 D₀⟩

#print axioms actualSideLines31
#print axioms actualSideModel31
#print axioms actualStrictRecognition31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
