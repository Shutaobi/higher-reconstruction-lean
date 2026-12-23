import HigherReconstruction.PaperJoins.Sec025OriginalWholeInPublishedKellerRestriction
import HigherReconstruction.PaperJoins.Sec025ActualOrdinaryRestrictionSquaresOnOriginalGraph

/-! Keller's comparison at the small dg quasi-equivalence, with the literal
graph lift specified at every degree and the actual square to the twisted
pair proved from cochain restriction.  The only external inputs here are
invertibility of the named ordinary arms, not commutation of native maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita Table.Walk Table.Walk.AmbientOrdinary25
universe u v w
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {O : Type w} {M : Table.{u,max u v,w} k O} {F : (Table.single U).Embedding M}

theorem framedOrdinaryClass_onLiteralArm25 (hF : Total F) (p : ℤ) (a : ordinaryClosedAt25 M p) :
    framedOrdinaryHHClass25 N p (ordinaryHHPull25 hF p (Quot.mk _ a)) =
      D.bar.cls p (toBar N (Cycle.restrict hF (ordinaryToWalkCycle a.val a.property))) := by
  change D.bar.cls p (toBar N (ordinaryToWalkCycle (actualOrdinaryFullPull25 hF a.val)
    (actualOrdinaryFullPull_closed25 hF a.val a.property))) = _
  rw [actualOrdinaryFullPull_cycle25]
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed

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
  {T : Finset I} {b : I → P k I} (C : Chart T b)
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

/-- Small -> full is only quasi on homs.  The map on Hochschild classes runs
in the other direction.  Its unique lifting takes place on its actual
triangular graph, not along a fake inverse on the Hom complex. -/
def originalSmallPublishedRestriction25 (p : ℤ)
    (hL : Function.Bijective (ordinaryHHPull25 (Hoch.left_total C.smallArrow) p))
    (hR : Function.Bijective (ordinaryHHPull25 (Hoch.right_total C.smallArrow) p)) :
    (fullSource b).bar.HH p ≃ (source C.ad).bar.HH p :=
  (((Equiv.ofBijective _ (Signed.framedOrdinaryHHClass_bij25 (fullFrame b) p)).symm.trans
    (Equiv.ofBijective _ hR).symm).trans (Equiv.ofBijective _ hL)).trans
      (Equiv.ofBijective _ (Signed.framedOrdinaryHHClass_bij25 (frame C.ad) p))

theorem originalSmallPublishedRestriction_onGraphClass25 (p : ℤ)
    (hL : Function.Bijective (ordinaryHHPull25 (Hoch.left_total C.smallArrow) p))
    (hR : Function.Bijective (ordinaryHHPull25 (Hoch.right_total C.smallArrow) p))
    (a : ordinaryHHQuot25 (glue C.smallArrow) p) :
    C.originalSmallPublishedRestriction25 p hL hR
      (Signed.framedOrdinaryHHClass25 (fullFrame b) p (ordinaryHHPull25 (Hoch.right_total C.smallArrow) p a)) =
      Signed.framedOrdinaryHHClass25 (frame C.ad) p (ordinaryHHPull25 (Hoch.left_total C.smallArrow) p a) := by
  let e := Equiv.ofBijective _ (Signed.framedOrdinaryHHClass_bij25 (fullFrame b) p)
  let r := Equiv.ofBijective _ hR
  let l := Equiv.ofBijective _ hL
  let f := Equiv.ofBijective _ (Signed.framedOrdinaryHHClass_bij25 (frame C.ad) p)
  change f (l (r.symm (e.symm (e (r a))))) = f (l a)
  rw [e.symm_apply_apply,r.symm_apply_apply]

/-- Both entries are the marked native classes of the very same ordinary
cocycle on the true small graph.  No independent endpoint witnesses. -/
theorem originalSmallPublishedRestriction_twoRawRows25 (p : ℤ)
    (hL : Function.Bijective (ordinaryHHPull25 (Hoch.left_total C.smallArrow) p))
    (hR : Function.Bijective (ordinaryHHPull25 (Hoch.right_total C.smallArrow) p))
    (a : ordinaryClosedAt25 (glue C.smallArrow) p) :
    C.originalSmallPublishedRestriction25 p hL hR
      ((fullSource b).bar.cls p (Signed.toBar (fullFrame b)
        (Cycle.restrict (Hoch.right_total C.smallArrow) (ordinaryToWalkCycle a.val a.property)))) =
      (source C.ad).bar.cls p (Signed.toBar (frame C.ad)
        (Cycle.restrict (Hoch.left_total C.smallArrow) (ordinaryToWalkCycle a.val a.property))) := by
  simpa only [Signed.framedOrdinaryClass_onLiteralArm25] using
    C.originalSmallPublishedRestriction_onGraphClass25 p hL hR (Quot.mk _ a)

variable (W : Potential k T)
local notation "Fbig" => (C.supportedPair C.supported W)

private theorem smallLeftHHsquare25 (p : ℤ) (a : ordinaryHHQuot25 (glue Fbig) p) :
    ordinaryHHPull25 (Hoch.left_total C.smallArrow) p (ordinaryHHPull25 (C.graph_full W) p a) =
      ordinaryHHPull25 (F:=C.colorIn W) (fun _ _ n => C.color_full W n) p
        (ordinaryHHPull25 (Hoch.left_total Fbig) p a) := by
  refine Quot.inductionOn a ?_
  intro z
  apply congrArg (fun v : ordinaryClosedAt25 (Table.single (algebra C.ad)) p => Quot.mk _ v)
  apply Subtype.ext
  exact C.originalSmallGraphLeftOrdinarySquare25 W z.val

private theorem smallRightHHsquare25 (p : ℤ) (a : ordinaryHHQuot25 (glue Fbig) p) :
    ordinaryHHPull25 (Hoch.right_total C.smallArrow) p (ordinaryHHPull25 (C.graph_full W) p a) =
      ordinaryHHPull25 C.whole_total p (ordinaryHHPull25 (Hoch.right_total Fbig) p a) := by
  refine Quot.inductionOn a ?_
  intro z
  apply congrArg (fun v : ordinaryClosedAt25 (Table.single (ordinaryAlgebra b)) p => Quot.mk _ v)
  apply Subtype.ext
  exact C.originalSmallGraphRightOrdinarySquare25 W z.val

/-- The actual KellerComposition square, in every degree and before forgetting
the actual colour false; the existing chart asks for p = -1.  Invert just
the B-side of the large graph. No left-arm density for the pair is needed. -/
theorem originalSmallPublishedRestriction_twistedComposite25 (p : ℤ)
    (hL : Function.Bijective (ordinaryHHPull25 (Hoch.left_total C.smallArrow) p))
    (hR : Function.Bijective (ordinaryHHPull25 (Hoch.right_total C.smallArrow) p))
    (hP : Function.Bijective (ordinaryHHPull25 (Hoch.right_total Fbig) p))
    (x : ordinaryHHQuot25 C.geometry.dg p) :
    C.originalSmallPublishedRestriction25 p hL hR
      (Signed.framedOrdinaryHHClass25 (fullFrame b) p (ordinaryHHPull25 C.whole_total p x)) =
    Signed.framedOrdinaryHHClass25 (frame C.ad) p
      (ordinaryHHPull25 (F:=C.colorIn W) (fun _ _ n => C.color_full W n) p
        (ordinaryHHPull25 (Hoch.left_total Fbig) p ((Equiv.ofBijective _ hP).symm x))) := by
  let z := (Equiv.ofBijective _ hP).symm x
  have hz : ordinaryHHPull25 (Hoch.right_total Fbig) p z = x :=
    (Equiv.ofBijective _ hP).apply_symm_apply x
  have hr := C.smallRightHHsquare25 W p z
  rw [hz] at hr
  rw [← hr,C.originalSmallPublishedRestriction_onGraphClass25,C.smallLeftHHsquare25]
#print axioms originalSmallPublishedRestriction_twoRawRows25
#print axioms originalSmallPublishedRestriction_twistedComposite25
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
