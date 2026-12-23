import HigherReconstruction.PaperJoins.Sec025ActualOrdinaryRestrictionBothColoursSameGraph

/-! The actual square of the two graphs at a chart.  On the off-diagonal the
functor uses postcomposition with C.agreement W; on either pure arm the
ordinary cochain restriction square commutes already before taking classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open PointRecovery PointRecovery.Morita Table.Graph Table.Walk Table.Walk.AmbientOrdinary25
open DiagonalBar.Paint
universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I] [CharZero k]
  {T : Finset I} {b : I → P k I} (C : Chart T b) (W : Potential k T)
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

private theorem smallGraphLeftMappedWord25 {a c : Unit}
    (w : Table.Walk (Table.single (algebra C.ad)) a c) :
    (w.map (left C.smallArrow)).map (C.graphSquare W) =
      (w.map (C.colorIn W)).map (left (C.supportedPair C.supported W)) := by
  induction w with
  | nil => rfl
  | cons f t ih =>
    simp only [Table.Walk.map_cons]
    rw [ih]; rfl

private theorem smallGraphRightMappedWord25 {a c : Unit}
    (w : Table.Walk (Table.single (ordinaryAlgebra b)) a c) :
    (w.map (right C.smallArrow)).map (C.graphSquare W) =
      (w.map C.wholeIn).map (right (C.supportedPair C.supported W)) := by
  induction w with
  | nil => rfl
  | cons f t ih =>
    simp only [Table.Walk.map_cons]
    rw [ih]; rfl

/-- Vertex false on the left; all arities, including the vertex itself. -/
theorem originalSmallGraphLeftOrdinarySquare25 {r : ℤ}
    (P : Product (glue (C.supportedPair C.supported W)) r) :
    actualOrdinaryFullPull25 (Hoch.left_total C.smallArrow)
        (actualOrdinaryFullPull25 (C.graph_full W) P) =
      actualOrdinaryFullPull25 (F:=C.colorIn W) (fun _ _ n => C.color_full W n)
        (actualOrdinaryFullPull25 (Hoch.left_total (C.supportedPair C.supported W)) P) := by
  apply (originalLayoutTermsEquiv25 (Table.single (algebra C.ad)) r).injective
  apply Subtype.ext
  funext a c n w h
  change terms (actualOrdinaryFullPull25 (Hoch.left_total C.smallArrow)
    (actualOrdinaryFullPull25 (C.graph_full W) P)) w h = terms
    (actualOrdinaryFullPull25 (F:=C.colorIn W) (fun _ _ n => C.color_full W n)
      (actualOrdinaryFullPull25 (Hoch.left_total (C.supportedPair C.supported W)) P)) w h
  apply (C.color_full W n).injective
  have l := actualOrdinaryFullPull_read25 (Hoch.left_total C.smallArrow)
    (actualOrdinaryFullPull25 (C.graph_full W) P) w h
  have t := actualOrdinaryFullPull_read25 (C.graph_full W) P (n:=n) (w.map (left C.smallArrow))
    (by rw [Table.Walk.deg_map,h])
  have s := actualOrdinaryFullPull_read25 (F:=C.colorIn W) (fun _ _ n => C.color_full W n)
    (actualOrdinaryFullPull25 (Hoch.left_total (C.supportedPair C.supported W)) P) w h
  have v := actualOrdinaryFullPull_read25 (Hoch.left_total (C.supportedPair C.supported W))
    P (n:=n) (w.map (C.colorIn W)) (by rw [Table.Walk.deg_map,h])
  exact ((congrArg ((C.colorIn W).push a c n) l).trans t).trans
    ((Table.Walk.term_congr (terms P) (C.smallGraphLeftMappedWord25 W w)).trans (s.trans v).symm)

/-- The other arm is exactly C.wholeIn, not a map chosen to cover its H⁰. -/
theorem originalSmallGraphRightOrdinarySquare25 {r : ℤ}
    (P : Product (glue (C.supportedPair C.supported W)) r) :
    actualOrdinaryFullPull25 (Hoch.right_total C.smallArrow)
        (actualOrdinaryFullPull25 (C.graph_full W) P) =
      actualOrdinaryFullPull25 C.whole_total
        (actualOrdinaryFullPull25 (Hoch.right_total (C.supportedPair C.supported W)) P) := by
  apply (originalLayoutTermsEquiv25 (Table.single (ordinaryAlgebra b)) r).injective
  apply Subtype.ext
  funext a c n w h
  change terms (actualOrdinaryFullPull25 (Hoch.right_total C.smallArrow)
    (actualOrdinaryFullPull25 (C.graph_full W) P)) w h = terms
    (actualOrdinaryFullPull25 C.whole_total
      (actualOrdinaryFullPull25 (Hoch.right_total (C.supportedPair C.supported W)) P)) w h
  apply (C.whole_total a c n).injective
  have l := actualOrdinaryFullPull_read25 (Hoch.right_total C.smallArrow)
    (actualOrdinaryFullPull25 (C.graph_full W) P) w h
  have t := actualOrdinaryFullPull_read25 (C.graph_full W) P (n:=n) (w.map (right C.smallArrow))
    (by rw [Table.Walk.deg_map,h])
  have s := actualOrdinaryFullPull_read25 C.whole_total
    (actualOrdinaryFullPull25 (Hoch.right_total (C.supportedPair C.supported W)) P) w h
  have v := actualOrdinaryFullPull_read25 (Hoch.right_total (C.supportedPair C.supported W))
    P (n:=n) (w.map C.wholeIn) (by rw [Table.Walk.deg_map,h])
  exact ((congrArg (C.wholeIn.push a c n) l).trans t).trans
    ((Table.Walk.term_congr (terms P) (C.smallGraphRightMappedWord25 W w)).trans (s.trans v).symm)

#print axioms originalSmallGraphLeftOrdinarySquare25
#print axioms originalSmallGraphRightOrdinarySquare25
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
