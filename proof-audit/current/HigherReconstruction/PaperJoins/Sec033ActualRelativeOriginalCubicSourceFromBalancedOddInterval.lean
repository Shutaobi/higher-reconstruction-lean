import HigherReconstruction.PaperJoins.Sec033ActualRelativeNativeDRPiZeroNamedInputAndReflection
import HigherReconstruction.PaperJoins.Sec033ActualRelativePositiveGaugeIntervalAndReach
import HigherReconstruction.PaperJoins.Sec031TwoActualDRZeroOneArrowsReflectOriginalOddConnectedness

/-! Internal final relative component argument for the original cubic
vertices. A balanced actual odd interval is reflected along the actual
relative fixed inclusion, transported *forward* along the actual fixed
restriction, and reflected along the actual relative selected Taylor
map. The result is the original source Step relation with both rows
eta-free, rather than the absolute contact-equivalence relation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open NativeOddPhysicalRows31
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Grid.Sym.Power.Slice.Indexed LinearRoof
open DR.Simplicial
open scoped Classical
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)} {W : ℕ}
set_option maxHeartbeats 1750000
set_option maxRecDepth 3500

def relativeStraight33 (D : DRData P j l M R)
    (hR : ∀ x,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) x →
      PeriodBalanced33 (Characteristic.Unfold.factor l.parity) (R x))
    (u : RelativeTargetVert33 P j M) : RelativeTargetVert33 P l M :=
  ⟨DR.straight D u.val,hR u.val.val u.property⟩

theorem relativeStrictVertex33 (D : DRData P j l M R)
    (hR : ∀ x,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) x →
      PeriodBalanced33 (Characteristic.Unfold.factor l.parity) (R x))
    (u : RelativeTargetVert33 P j M) :
    relativeTargetPoints33 P l M (relativeStraight33 D hR u) =
      (actualRelativeStrictMCMap33 D hR).app 0 (relativeTargetPoints33 P j M u) := by
  apply Subtype.ext
  exact actualSideStrictVertex31 D u.val

private theorem actualSideEvenPointEq33 (P : Palette k I) (W : ℕ)
    (u : DR.Vert P .even (W:ℤ)) :
    (actualSidePoints31 P .even (W:ℤ)) u = nativeTargetPoints31 P W u := by
  apply Subtype.ext
  change actualSideScalarEquiv31 P .even (W:ℤ) (DR.Hochschild.initial u)=
    nativeTargetScalarEquiv31 P W (DR.Hochschild.initial u)
  rw [actualSideScalarEquiv_at31,nativeTargetScalarEquiv_at31]
  rfl

theorem relativeSelectedVertex33 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (hw : 1<W) (hs : Swap ((Cubic.selected A o P).flow hw)) (hc : Core ((Cubic.selected A o P).flow hw) o)
    (u : RelativeSourceVert33 (W:=W) (k:=k) o) (v : RelativeTargetVert33 P .even (W:ℤ))
    (e : v.val = DR.push ((Cubic.selected A o P).flow hw) hs hc u.val) :
    relativeTargetPoints33 P .even (W:ℤ) v =
      (actualSelectedRelativeNativeMCMap33 A o P hw hs hc).app 0 (relativeSourcePoints33 o u) := by
  apply Subtype.ext
  change actualSidePoints31 P .even (W:ℤ) v.val =
    (mcMap o ((Cubic.selected A o P).flow hw) hs hc).app 0 (nativeSourcePoints31 o u.val)
  rw [e,actualSideEvenPointEq33]
  exact nativeNonlinearVertexMap31 o _ hs hc u.val

omit [CharZero k] [Fintype I] in
private theorem sourceEtaFree33 (f : MvPowerSeries I k) : Weight.EtaFree33 (Weight.source f) := by
  intro s hs
  change Weight.pureU (-f) s=0
  have h : s≠∅ := by intro e; subst s; simp at hs
  rw [Weight.pureU,if_neg h]

theorem actualRelativeSourceFromBalancedOddInterval33
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K)
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f g : MvPowerSeries I k}
    (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    {V : Arrays P} (vMC : MC P .fixed (W:ℤ) V)
    (vRead : HigherReconstruction.OddRoof.Taylor.restrict P V =
      evenPoint P (((Cubic.selected A o P).geometry.family P).actual g))
    {a b : ℕ→Arrays P}
    (path : MCInterval P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f)) V a b)
    (ha : ∀ n,PeriodBalanced33 2 (a n)) (hb : ∀ n,PeriodBalanced33 2 (b n)) :
    Weight.RelativeConnected33 o W (Weight.source f) (Weight.source g) := by
  have hW : 3<W := by omega
  let N (t : MvPowerSeries I k) := ((Cubic.selected A o P).geometry.family P).actual t
  let T := (Cubic.selected A o P).flow hw
  have seven : Grid.Sym.Power.Slice.Indexed.Seven (Stokes.augment (Configuration.raw A o P)) o :=
    (Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf)
  have bG : PeriodBalanced33 2 (oddPoint P (N f)) := path.start ▸ ha 0
  have bF : PeriodBalanced33 2 V := periodBalanced_reaches33 P ha path.finish
  let u : RelativeTargetVert33 P .fixed (W:ℤ) :=
    ⟨⟨oddPoint P (N f),(diagram P (N f) large (selected_square seven large hf)).1⟩,bG⟩
  let v : RelativeTargetVert33 P .fixed (W:ℤ) :=
    ⟨⟨V,vMC⟩,bF⟩
  let uo := relativeStraight33 (inclusion_DR P (W:ℤ)) (fun _ h=>h) u
  let vo := relativeStraight33 (inclusion_DR P (W:ℤ)) (fun _ h=>h) v
  obtain ⟨edge⟩ := relativeNativeTargetArcOfInterval33 P .odd (W:ℤ) uo vo path ha hb
  have e : (actualArcSketch31 (actualRelativeTargetWindows33 P .odd (W:ℤ)).imageLocus33).Linked
      (relativeTargetPoints33 P .odd (W:ℤ) uo) (relativeTargetPoints33 P .odd (W:ℤ) vo) :=
    .rel _ _ ⟨edge⟩
  have e' : (actualArcSketch31 (actualRelativeTargetWindows33 P .odd (W:ℤ)).imageLocus33).Linked
      ((actualRelativeInclusionMCMap33 P (W:ℤ)).app 0 (relativeTargetPoints33 P .fixed (W:ℤ) u))
      ((actualRelativeInclusionMCMap33 P (W:ℤ)).app 0 (relativeTargetPoints33 P .fixed (W:ℤ) v)) := by
    have eu : relativeTargetPoints33 P .odd (W:ℤ) uo =
        (actualRelativeInclusionMCMap33 P (W:ℤ)).app 0 (relativeTargetPoints33 P .fixed (W:ℤ) u) :=
      relativeStrictVertex33 (inclusion_DR P (W:ℤ)) (fun _ h=>h) u
    have ev : relativeTargetPoints33 P .odd (W:ℤ) vo =
        (actualRelativeInclusionMCMap33 P (W:ℤ)).app 0 (relativeTargetPoints33 P .fixed (W:ℤ) v) :=
      relativeStrictVertex33 (inclusion_DR P (W:ℤ)) (fun _ h=>h) v
    rw [←eu,←ev]
    exact e
  have fixedPath := actualRelativeComponentReflect33 (actualRelativeInclusionMCMap33 P (W:ℤ))
    (dr.inclusion P W (fun _ hr=>actualRelativeFixedInclusionQuasi33 A o P hw hr)) e'
  let R := actualRelativeLiteralMCMap33 P (W:ℤ)
  have evenPath : (actualArcSketch31 (actualRelativeTargetWindows33 P .even (W:ℤ)).imageLocus33).Linked
      (R.app 0 (relativeTargetPoints33 P .fixed (W:ℤ) u))
      (R.app 0 (relativeTargetPoints33 P .fixed (W:ℤ) v)) := by
    exact Quotient.exact (congrArg (actualSimplicialComponents31 R) (Quotient.sound fixedPath))
  let ue := relativeStraight33 (literal_DR P (W:ℤ)) (fun _ h=>periodBalanced_restrict33 P h) u
  let ve := relativeStraight33 (literal_DR P (W:ℤ)) (fun _ h=>periodBalanced_restrict33 P h) v
  have er : (actualArcSketch31 (actualRelativeTargetWindows33 P .even (W:ℤ)).imageLocus33).Linked
      (relativeTargetPoints33 P .even (W:ℤ) ue) (relativeTargetPoints33 P .even (W:ℤ) ve) := by
    have eu : relativeTargetPoints33 P .even (W:ℤ) ue =
        R.app 0 (relativeTargetPoints33 P .fixed (W:ℤ) u) :=
      relativeStrictVertex33 (literal_DR P (W:ℤ)) (fun _ h=>periodBalanced_restrict33 P h) u
    have ev : relativeTargetPoints33 P .even (W:ℤ) ve =
        R.app 0 (relativeTargetPoints33 P .fixed (W:ℤ) v) :=
      relativeStrictVertex33 (literal_DR P (W:ℤ)) (fun _ h=>periodBalanced_restrict33 P h) v
    rw [eu,ev]
    exact evenPath
  let lf : RelativeSourceVert33 (W:=W) (k:=k) o :=
    ⟨⟨Weight.source f,Weight.source_point o hW hf⟩,sourceEtaFree33 f⟩
  let lg : RelativeSourceVert33 (W:=W) (k:=k) o :=
    ⟨⟨Weight.source g,Weight.source_point o hW hg⟩,sourceEtaFree33 g⟩
  have vf : evenPoint P (N f)=T.star lf.val.val :=
    (evaluation_iff T (((Weight.actual k o W).vertices _).mp lf.val.property).1 _).mp
      (selected_evaluation A o P hw hW hf)
  have vg : evenPoint P (N g)=T.star lg.val.val :=
    (evaluation_iff T (((Weight.actual k o W).vertices _).mp lg.val.property).1 _).mp
      (selected_evaluation A o P hw hW hg)
  have D := (dg_iff T o).mpr (Unsuspend.all_dg (A:=A) (o:=o) (P:=P) cf hw)
  have ef : ue.val = DR.push T D.1 D.2 lf.val := by
    apply Subtype.ext
    change HigherReconstruction.OddRoof.Taylor.restrict P (oddPoint P (N f)) = T.star lf.val.val
    rw [endpoint_restrict,vf]
  have eg : ve.val = DR.push T D.1 D.2 lg.val := by
    apply Subtype.ext
    change HigherReconstruction.OddRoof.Taylor.restrict P V = T.star lg.val.val
    rw [vRead,vg]
  rw [relativeSelectedVertex33 A o P hw D.1 D.2 lf ue ef,
    relativeSelectedVertex33 A o P hw D.1 D.2 lg ve eg] at er
  exact actualRelativeSelectedReflect33 o dr A P hw D.1 D.2 lf lg er


/-- Even parity requires no detour through the Clifford inclusion.
The original actual relative even interval already lies in the
relative target of the selected Taylor map. -/
theorem actualRelativeSourceFromBalancedEvenInterval33
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K)
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f g : MvPowerSeries I k}
    (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    {a b : ℕ→Arrays P}
    (path : MCInterval P .even (W:ℤ)
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual g)) a b)
    (ha : ∀ n,PeriodBalanced33 1 (a n)) (hb : ∀ n,PeriodBalanced33 1 (b n)) :
    Weight.RelativeConnected33 o W (Weight.source f) (Weight.source g) := by
  have hW : 3<W := by omega
  let N (t : MvPowerSeries I k) := ((Cubic.selected A o P).geometry.family P).actual t
  let T := (Cubic.selected A o P).flow hw
  have mc := IntervalQuotient.interval_vertices path
  have bG : PeriodBalanced33 1 (evenPoint P (N f)) := path.start ▸ ha 0
  have bF : PeriodBalanced33 1 (evenPoint P (N g)) := periodBalanced_reaches33 P ha path.finish
  let u : RelativeTargetVert33 P .even (W:ℤ) := ⟨⟨evenPoint P (N f),mc.1⟩,bG⟩
  let v : RelativeTargetVert33 P .even (W:ℤ) := ⟨⟨evenPoint P (N g),mc.2⟩,bF⟩
  obtain ⟨edge⟩ := relativeNativeTargetArcOfInterval33 P .even (W:ℤ) u v path ha hb
  have er : (actualArcSketch31 (actualRelativeTargetWindows33 P .even (W:ℤ)).imageLocus33).Linked
      (relativeTargetPoints33 P .even (W:ℤ) u) (relativeTargetPoints33 P .even (W:ℤ) v) :=
    .rel _ _ ⟨edge⟩
  let lf : RelativeSourceVert33 (W:=W) (k:=k) o :=
    ⟨⟨Weight.source f,Weight.source_point o hW hf⟩,sourceEtaFree33 f⟩
  let lg : RelativeSourceVert33 (W:=W) (k:=k) o :=
    ⟨⟨Weight.source g,Weight.source_point o hW hg⟩,sourceEtaFree33 g⟩
  have vf : evenPoint P (N f)=T.star lf.val.val :=
    (evaluation_iff T (((Weight.actual k o W).vertices _).mp lf.val.property).1 _).mp
      (selected_evaluation A o P hw hW hf)
  have vg : evenPoint P (N g)=T.star lg.val.val :=
    (evaluation_iff T (((Weight.actual k o W).vertices _).mp lg.val.property).1 _).mp
      (selected_evaluation A o P hw hW hg)
  have D := (dg_iff T o).mpr (Unsuspend.all_dg (A:=A) (o:=o) (P:=P) cf hw)
  rw [relativeSelectedVertex33 A o P hw D.1 D.2 lf u (Subtype.ext vf),
    relativeSelectedVertex33 A o P hw D.1 D.2 lg v (Subtype.ext vg)] at er
  exact actualRelativeSelectedReflect33 o dr A P hw D.1 D.2 lf lg er

#print axioms actualRelativeSourceFromBalancedEvenInterval33
#print axioms relativeStrictVertex33
#print axioms relativeSelectedVertex33
#print axioms actualRelativeSourceFromBalancedOddInterval33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
