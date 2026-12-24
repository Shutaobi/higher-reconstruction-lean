import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneMarkedOldLinesEquiv
import HigherReconstruction.PaperJoins.Sec031ActualAllDimNonlinearDRScalarModel

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval
open DR.Simplicial
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (o : Weight.Labels I) (P : Palette k I)

/- The original source raw shifted b_{0,1} is the flip of b_{1,0},
because the raw definition already contains χ(-1) and the genuine Lie
skew law on the original source. Surjectivity uses the actual window. -/
omit [CharZero k] in
theorem nativeSourceIntervalMixedFlip31 : (polyOps k o W).IntervalMixedFlip31 := by
  intro m a b
  obtain ⟨x,rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=1) (m:=m) a
  obtain ⟨y,rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=0) (m:=m) b
  change (Weight.χ k (-1) • DR.Vectors.op o k W 0 1 m)
      (Weight.window k I W 0 m y) (Weight.window k I W 1 m x) =
    (Weight.χ k 0 • DR.Vectors.op o k W 1 0 m)
      (Weight.window k I W 1 m x) (Weight.window k I W 0 m y)
  simp only [LinearMap.smul_apply,DR.Vectors.op_at,Weight.Shell.cut_b]
  have e : Weight.Shell.B o k W 0 1 y x = -(Weight.Shell.B o k W 1 0 x y) :=
    Subtype.ext (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Forms.source_skew o x.val y.val)
  rw [e]
  change Weight.χ k (-1) • Weight.window k I W 1 m (-(Weight.Shell.B o k W 1 0 x y)) =
    Weight.χ k 0 • Weight.window k I W 1 m (Weight.Shell.B o k W 1 0 x y)
  have hneg : Weight.window k I W 1 m (-(Weight.Shell.B o k W 1 0 x y)) =
      -(Weight.window k I W 1 m (Weight.Shell.B o k W 1 0 x y)) :=
    map_neg (Weight.window k I W 1 m) (Weight.Shell.B o k W 1 0 x y)
  rw [hneg,
    show Weight.χ k (-1) = -1 by norm_num [Weight.χ],
    show Weight.χ k 0 = 1 by norm_num [Weight.χ]]
  let v : Weight.Window k I W 1 m := Weight.window k I W 1 m (Weight.Shell.B o k W 1 0 x y)
  change (-1:k) • (-v) = (1:k) • v
  calc
    (-1:k) • (-v) = -(-v) := neg_one_smul k (-v)
    _ = v := neg_neg v
    _ = (1:k) • v := (one_smul k v).symm

/-- The same actual finite quotient on the even Hochschild side, not a
separately supplied identification of an arbitrary quotient. -/
theorem nativeTargetIntervalMixedFlip31 : (hochOps P W).IntervalMixedFlip31 := by
  intro m a b
  obtain ⟨x,rfl⟩ := (layer P .even (W:ℤ) 1 m).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (layer P .even (W:ℤ) 0 m).mkQ_surjective b
  change (Weight.χ k (-1) • IntervalQuotient.b P .even (W:ℤ) 0 1 m)
      (IntervalQuotient.cut P .even (W:ℤ) 0 m y) (IntervalQuotient.cut P .even (W:ℤ) 1 m x) =
    (Weight.χ k 0 • IntervalQuotient.b P .even (W:ℤ) 1 0 m)
      (IntervalQuotient.cut P .even (W:ℤ) 1 m x) (IntervalQuotient.cut P .even (W:ℤ) 0 m y)
  simp only [LinearMap.smul_apply,IntervalQuotient.cut_b]
  have e : IntervalQuotient.B P .even (W:ℤ) 0 1 y x =
      -(IntervalQuotient.B P .even (W:ℤ) 1 0 x y) := by
    apply Subtype.ext
    change (IntervalQuotient.B P .even (W:ℤ) 0 1 y x).val =
      -(IntervalQuotient.B P .even (W:ℤ) 1 0 x y).val
    simp only [IntervalQuotient.B_val]
    exact HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Forms.target_skew P .even x.val y.val
  rw [e]
  change Weight.χ k (-1) • IntervalQuotient.cut P .even (W:ℤ) 1 m
      (-(IntervalQuotient.B P .even (W:ℤ) 1 0 x y)) =
    Weight.χ k 0 • IntervalQuotient.cut P .even (W:ℤ) 1 m
      (IntervalQuotient.B P .even (W:ℤ) 1 0 x y)
  rw [(IntervalQuotient.cut P .even (W:ℤ) 1 m).map_neg,
    show Weight.χ k (-1) = -1 by norm_num [Weight.χ],
    show Weight.χ k 0 = 1 by norm_num [Weight.χ],neg_one_smul,one_smul,neg_neg]

theorem nativeSourcePointWindowExact31 (u : Left o W k) (m : ℕ) :
    (polyOps k o W).nativePointWindow31 ((nativeSourcePoints31 o) u).val m =
      Weight.window k I W 1 m (DR.Vectors.initial u) := by
  change (polyOps k o W).nativePointWindow31
    (nativeSourceScalarEquiv31 o (DR.Vectors.initial u)) m = _
  rw [nativeSourceScalarEquiv_at31]
  change nativePointCutEquiv31 k _
    (Weight.window k I W 1 m (DR.Vectors.initial u) ⊗ₜ[k] unitForm k 0) = _
  rw [nativePointCutPure31,asScalar_one _ rfl,one_smul]

theorem nativeTargetPointWindowExact31 (u : DR.Vert P .even (W:ℤ)) (m : ℕ) :
    (hochOps P W).nativePointWindow31 ((nativeTargetPoints31 P W) u).val m =
      IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial u) := by
  change (hochOps P W).nativePointWindow31
    (nativeTargetScalarEquiv31 P W (DR.Hochschild.initial u)) m = _
  rw [nativeTargetScalarEquiv_at31]
  change nativePointCutEquiv31 k _
    (IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial u) ⊗ₜ[k] unitForm k 0) = _
  rw [nativePointCutPure31,asScalar_one _ rfl,one_smul]

/-- Original DR.Vectors.Omega and the actual HRForms source arcs have
the same two windows, marked scalar vertices, curvature and evolution.
Their equivalence is an actual theorem, not preferred model data. -/
def nativeSourceLines31 (u v : Left o W k) :
    DR.Vectors.Omega u v ≃ (polyMC k o W).Arc ((nativeSourcePoints31 o) u) ((nativeSourcePoints31 o) v) := by
  let A := polyOps k o W
  let e : (DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) ≃ IntervalPair31 A :=
    Equiv.refl _
  let E : DR.Vectors.Omega u v ≃ NativeOldIntervalRows31 A
      ((nativeSourcePoints31 o) u).val ((nativeSourcePoints31 o) v).val := by
    refine e.subtypeEquiv ?_
    intro q
    apply forall_congr'
    intro m
    rw [DR.Vectors.level,nativeSourcePointWindowExact31,nativeSourcePointWindowExact31]
    have h10 : A.B 0 (-1) m = DR.Vectors.op o k W 1 0 m := by
      change Weight.χ k 0 • DR.Vectors.op o k W 1 0 m = _
      norm_num [Weight.χ]
    have h11 : A.B 0 0 m = DR.Vectors.op o k W 1 1 m := by
      change Weight.χ k 0 • DR.Vectors.op o k W 1 1 m = _
      norm_num [Weight.χ]
    rw [h10,h11]
    rfl
  exact E.trans (nativeActualArcOldLineEquiv31 A (nativeSourceIntervalMixedFlip31 (W:=W) o)
    ((nativeSourcePoints31 o) u) ((nativeSourcePoints31 o) v))

/-- The corresponding genuine old-Hochschild/actual-even-model line
equivalence, not an abstract theorem over unrecognized models. -/
def nativeTargetLines31 (u v : DR.Vert P .even (W:ℤ)) :
    DR.Hochschild.Omega u v ≃ (hochMC P W).Arc ((nativeTargetPoints31 P W) u) ((nativeTargetPoints31 P W) v) := by
  let A := hochOps P W
  let e : (DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0) ≃ IntervalPair31 A :=
    Equiv.refl _
  let E : DR.Hochschild.Omega u v ≃ NativeOldIntervalRows31 A
      ((nativeTargetPoints31 P W) u).val ((nativeTargetPoints31 P W) v).val := by
    refine e.subtypeEquiv ?_
    intro q
    apply forall_congr'
    intro m
    rw [DR.Hochschild.level,nativeTargetPointWindowExact31,nativeTargetPointWindowExact31]
    have h10 : A.B 0 (-1) m = IntervalQuotient.b P .even (W:ℤ) 1 0 m := by
      change Weight.χ k 0 • IntervalQuotient.b P .even (W:ℤ) 1 0 m = _
      norm_num [Weight.χ]
    have h11 : A.B 0 0 m = IntervalQuotient.b P .even (W:ℤ) 1 1 m := by
      change Weight.χ k 0 • IntervalQuotient.b P .even (W:ℤ) 1 1 m = _
      norm_num [Weight.χ]
    rw [h10,h11]
    rfl
  exact E.trans (nativeActualArcOldLineEquiv31 A (nativeTargetIntervalMixedFlip31 (W:=W) P)
    ((nativeTargetPoints31 P W) u) ((nativeTargetPoints31 P W) v))

#print axioms nativeSourceIntervalMixedFlip31
#print axioms nativeTargetIntervalMixedFlip31
#print axioms nativeSourcePointWindowExact31
#print axioms nativeTargetPointWindowExact31
#print axioms nativeSourceLines31
#print axioms nativeTargetLines31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
