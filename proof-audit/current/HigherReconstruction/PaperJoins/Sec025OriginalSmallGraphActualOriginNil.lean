import HigherReconstruction.PaperJoins.Sec025OriginalSmallPublishedGraphComposites

/-! For the rank step in 2.5 no twisted pair is needed. The mixed identity
in the *one-object quasi-equivalence graph* identifies the true reduced
and full zero heads.  Read their common matrix modulo the closed point;
nilpotence then comes from the marked coordinate on the given Morita path. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
open KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita Table.Graph Table.Walk Table.Walk.AmbientOrdinary25
open DiagonalBar.Paint
universe u v
variable {k : Type u} [Field k] [CharZero k] {I I' : Type v}
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {T : Finset I} {T' : Finset I'} {b : I → P k I} {b' : I' → P k I'}
  (C : Chart T b) (C' : Chart T' b')

/- Domain is *literally* the H⁰-composition ring of the B vertex of
the small graph. Use the original Clean residue, not a chosen character. -/
private def fullVertexResidue25 :
    H0 ((Table.single (ordinaryAlgebra b)).atLabel ()) →+* End k I where
  toFun := Keller.reduce C.clean 0
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := map_one (small k I)
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := H0.onto ((Table.single (ordinaryAlgebra b)).atLabel ()) x
    obtain ⟨b₁,rfl⟩ := H0.onto ((Table.single (ordinaryAlgebra b)).atLabel ()) y
    rw [H0.product]
    exact map_mul (small k I) a.val.val b₁.val.val

private theorem smallZeroCycleResidue25 (x : (Table.single (algebra C.ad)).ZMap () () 0) :
    C.fullVertexResidue25 (C.smallArrow.mapH () () (Table.degreeZero x)) =
      small k I x.val.val := by
  let f := C.smallArrow.arrow.f () ()
  change Keller.reduce C.clean 0 ((DiagonalClasses.onH f 0)
    ((DiagonalClasses.cls (Λ:=k) ((Table.single (algebra C.ad)).hom () ()) (0:ℤ)).toFun x)) = _
  exact (congrArg (Keller.reduce C.clean 0) (onH_cls f x)).trans
    ((Keller.reduce_cycle C.clean (onCycles f 0 x)).trans (by rfl))

private theorem physicalSmallValue25 (z : (source C.ad).bar.cycles (-1)) :
    C.val (-1) ((source C.ad).bar.cls (-1) z) =
      small k I (realize k T (z.val 1)) :=
  (C.val_eq z).trans (by rfl)

private theorem reduceOnActualSmallEmpty25 (l : Table.Walk.Cycle (Table.single (algebra C.ad)) 0) :
    C.val (-1) ((source C.ad).bar.cls (-1) (Signed.toBar (frame C.ad) (p:=-1) (Signed.zeroUp l))) =
      C.fullVertexResidue25 (C.smallArrow.mapH () () (Table.degreeZero (l.jet.z ()))) := by
  let z : (source C.ad).bar.cycles (-1) := MonoObject.symbolAt (frame C.ad) l
  have term : (frame C.ad).Taylor z [] PUnit.unit = (l.jet.z ()).val :=
    (congrFun (congrFun (MonoObject.symbolAt_eq (frame C.ad) l) []) PUnit.unit).trans (l.empty ())
  have raw : realize k T (z.val 1) = (l.jet.z ()).val.val :=
    (C.decoded_empty z).symm.trans (congrArg Subtype.val term)
  exact (congrArg (fun a : (source C.ad).bar.cycles (-1) => C.val (-1) ((source C.ad).bar.cls (-1) a))
    (Signed.same_symbol (frame C.ad) l)).trans ((C.physicalSmallValue25 z).trans
      ((congrArg (small k I) raw).trans (C.smallZeroCycleResidue25 (l.jet.z ())).symm))

/- Separate the ring coercion and the reverse equivalence at the Hom before
any concrete large geometry is elaborated. -/
omit [CharZero k] in
private theorem ringHeadOfLiteralImage25
    {O O' : Type*} {L₀ : Table k O} {M₀ : Table k O'} (F₀ : L₀.Embedding M₀)
    (Z : M₀.Center) (i : O) (x : L₀.Hom i i 0) (e : Z.val (F₀.obj i) = F₀.mapH i i x) :
    (F₀.restrictCenter Z).asRing i = (show H0 (L₀.atLabel i) from x) := by
  change (F₀.mapH i i).symm (Z.val (F₀.obj i)) = x
  exact (F₀.mapH i i).symm_apply_eq.mpr e

private theorem trueSmallGraphOrigin25
    (hL : Function.Bijective (ordinaryHHPull25 (Hoch.left_total C.smallArrow) (-1)))
    (hR : Function.Bijective (ordinaryHHPull25 (Hoch.right_total C.smallArrow) (-1)))
    (a : ordinaryHHQuot25 (glue C.smallArrow) (-1)) :
    C.val (-1) (C.originalSmallPublishedRestriction25 (-1) hL hR
      (Signed.framedOrdinaryHHClass25 (fullFrame b) (-1)
        (ordinaryHHPull25 (Hoch.right_total C.smallArrow) (-1) a))) =
      C.fullVertexResidue25 (ordinaryHHZeroHead25 (Table.single (ordinaryAlgebra b)) ()
        (ordinaryHHPull25 (Hoch.right_total C.smallArrow) (-1) a)) := by
  rw [C.originalSmallPublishedRestriction_onGraphClass25]
  refine Quot.inductionOn a ?_
  intro a
  rw [Signed.framedOrdinaryClass_onLiteralArm25]
  let c := ordinaryToWalkCycle a.val a.property
  let l := Cycle.restrict (Hoch.left_total C.smallArrow) c
  let r := Cycle.restrict (Hoch.right_total C.smallArrow) c
  refine (C.reduceOnActualSmallEmpty25 l).trans ?_
  have eL : l.jet.z () = lval C.smallArrow c.jet () := by
    apply Subtype.ext
    exact (Cycle.restrict_eq (Hoch.left_total C.smallArrow) c) (.nil ()) rfl
  have eR : r.jet.z () = rval C.smallArrow c.jet () := by
    apply Subtype.ext
    exact (Cycle.restrict_eq (Hoch.right_total C.smallArrow) c) (.nil ()) rfl
  apply congrArg C.fullVertexResidue25
  change C.smallArrow.mapH () () (Table.degreeZero (l.jet.z ())) =
    Table.degreeZero ((ordinaryToWalkCycle _ (actualOrdinaryFullPull_closed25
      (Hoch.right_total C.smallArrow) a.val a.property)).jet.z ())
  rw [actualOrdinaryFullPull_cycle25]
  change C.smallArrow.mapH () () (Table.degreeZero (l.jet.z ())) = Table.degreeZero (r.jet.z ())
  rw [eL,eR]
  exact seam_class C.smallArrow c.jet ()

/-- The two origin/nil fields of the actual cancel step use this theorem
and its reversed instance, not a filler for a triangular pair at W=0.
It is specialized to the actual marked scalar coordinate j.  The Trail is
on the indicated G; no unmarked identification of residues is required. -/
theorem originalKellerCoordinate_nilAtSameUntwistedPoint25
    (G : Route C.geometry C'.geometry)
    (K : ∀ n : ℤ, Function.Bijective (ordinaryHHPull25 C.whole_total n))
    (K' : ∀ n : ℤ, Function.Bijective (ordinaryHHPull25 C'.whole_total n))
    (tr : Hoch.Trail G (C.wholeInPublishedAtlas25 K) (C'.wholeInPublishedAtlas25 K'))
    (hL : Function.Bijective (ordinaryHHPull25 (Hoch.left_total C.smallArrow) (-1)))
    (hR : Function.Bijective (ordinaryHHPull25 (Hoch.right_total C.smallArrow) (-1)))
    (j : I') :
    let f := C.onGenerators C' (C.wholeInPublishedPoint25 K) (C'.wholeInPublishedPoint25 K') tr
    IsNilpotent (C.val (-1) (C.originalSmallPublishedRestriction25 (-1) hL hR
      (f.op (-1) (Vector.z b' j)))) := by
  intro f
  let A := C.wholeInPublishedAtlas25 K
  let R := C.wholeInPublishedPoint25 K
  let R' := C'.wholeInPublishedPoint25 K'
  let x := f.op (-1) (Vector.z b' j)
  let Z := G.center (C'.acting j)
  obtain ⟨a,ha⟩ := A.onto (R.lift.run (-1) x)
  let c := ordinaryToWalkCycle a.val a.property
  let Bclass := ordinaryHHPull25 C.whole_total (-1) (Quot.mk _ a)
  have hx : Signed.framedOrdinaryHHClass25 (fullFrame b) (-1) Bclass = x := by
    change R.run.run (-1) (A.classOf a) = x
    rw [ha]
    exact R.run.after_inv R.bijective x
  have qz : R.character.act x = Z :=
    (C.onGenerators_natural C' R R' tr (Vector.z b' j)).trans (congrArg G.center (R'.character.scalar j))
  have atK : Z.val C.Kpoint = Table.degreeZero (c.jet.z C.Kpoint) := by
    rw [← qz]
    change (A.act (R.lift.run (-1) x)).val C.Kpoint = _
    rw [← ha]
    exact A.value a C.Kpoint
  have hpush : C.wholeIn.mapH () () (ordinaryHHZeroHead25 (Table.single (ordinaryAlgebra b)) () Bclass) =
      Table.degreeZero (c.jet.z C.Kpoint) := by
    change C.wholeIn.mapH () () (Table.degreeZero
      ((ordinaryToWalkCycle _ (actualOrdinaryFullPull_closed25 C.whole_total a.val a.property)).jet.z ())) = _
    rw [actualOrdinaryFullPull_cycle25]
    change Table.degreeZero (L:=C.geometry.dg) (U:=C.Kpoint) (V:=C.Kpoint)
      (onCycles (C.wholeIn.arrow.f () ()) 0 ((Cycle.restrict C.whole_total c).jet.z ())) = _
    apply congrArg (Table.degreeZero (L:=C.geometry.dg) (U:=C.Kpoint) (V:=C.Kpoint))
    apply Subtype.ext
    exact (Cycle.restrict_eq C.whole_total c) (.nil ()) rfl
  have hval := ringHeadOfLiteralImage25 C.wholeIn Z ()
    (ordinaryHHZeroHead25 (Table.single (ordinaryAlgebra b)) () Bclass) (atK.trans hpush.symm)
  have nilH := C.wholeIn.preservesNil Z () (C.nil_pull C' G C.Kpoint j)
  rw [hval] at nilH
  have snil := nilH.map C.fullVertexResidue25
  obtain ⟨g,hg⟩ := hR.surjective Bclass
  have eg := C.trueSmallGraphOrigin25 hL hR g
  rw [hg,hx] at eg
  change IsNilpotent (C.val (-1) (C.originalSmallPublishedRestriction25 (-1) hL hR x))
  rw [eg]
  exact snil

#print axioms originalKellerCoordinate_nilAtSameUntwistedPoint25
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
