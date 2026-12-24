import HigherReconstruction.PaperJoins.Sec031OriginalDREquivalenceOnActualPiZeroWithoutGlobalInverse
import HigherReconstruction.HHAngularCFDictionary
/-! Directed form of the odd manuscript recovery. To turn an *existing*
original odd path into a source path, only injectivity on components for
the fixed inclusion and for the particular selected Taylor map is needed.
No DR theorem is used on the restriction leg; that map takes paths forward.
No surjectivity, Whitehead inverse, or blanket condition on all charts. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]

/-- Data of the original arrow and the identification of its very vertices.
The only external homotopy-theoretic implication subsequently used is
injectivity of its actual induced map on pi-zero. -/
structure ActualMCArrowRecognition31 {S T : Sketch} (g : S.V→T.V) where
  src : SetData
  tgt : SetData
  s : Model S src
  t : Model T tgt
  f : Map src tgt
  vertex : ∀x,t.pts (g x)=f.app 0 (s.pts x)

theorem reflect_original_recognized_arrow_from_injection_only31 {S T : Sketch} {g : S.V→T.V}
    (a : ActualMCArrowRecognition31 (S:=S) (T:=T) g)
    (hi : Function.Injective (actualSimplicialComponents31 a.f)) {x y : S.V}
    (h : T.Linked (g x) (g y)) : S.Linked x y := by
  have fw : Sketch.Covers (X:=T) (Y:=actualArcSketch31 a.tgt) a.t.pts :=
    fun x y e=>a.t.lines x y e
  have q : actualSimplicialComponents31 a.f
      (Quotient.mk (actualArcSetoid31 a.src) (a.s.pts x)) =
      actualSimplicialComponents31 a.f (Quotient.mk (actualArcSetoid31 a.src) (a.s.pts y)) := by
    change Quotient.mk (actualArcSetoid31 a.tgt) (a.f.app 0 (a.s.pts x)) =
      Quotient.mk (actualArcSetoid31 a.tgt) (a.f.app 0 (a.s.pts y))
    rw [←a.vertex,←a.vertex]
    exact Quotient.sound (Sketch.carry fw h)
  have exactSource : (actualArcSketch31 a.src).Linked (a.s.pts x) (a.s.pts y) :=
    Quotient.exact (hi q)
  have bw : Sketch.Covers (X:=actualArcSketch31 a.src) (Y:=S) a.s.pts.symm := by
    intro u v e
    exact (a.s.lines _ _).symm (by simpa only [Equiv.apply_symm_apply] using e)
  simpa only [Equiv.symm_apply_apply] using Sketch.carry bw exactSource

def original_selected_cubic_Taylor_vertex_map31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {W : ℕ}
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P) :
    (weighted k o W).V → (arrays P .even (W:ℤ)).V :=
  let T := (Cubic.selected A o P).flow hw
  let d := (dg_iff T o).mpr (Unsuspend.all_dg (A:=A) (o:=o) (P:=P) cf hw)
  push T d.1 d.2

/-- The two particular arrows satisfy the actual stated filtered DR hypotheses,
including each stage quasi-isomorphism; there is no missing premise
saying that the alleged Taylor arrow is a filtered quasi-isomorphism. -/
theorem the_two_specific_maps_are_genuine_DR_instances31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {W : ℕ}
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P) :
    InstanceOf k I (arrays P .fixed (W:ℤ)) (arrays P .odd (W:ℤ))
      (straight (inclusion_DR P (W:ℤ))) ∧
    InstanceOf k I (weighted k o W) (arrays P .even (W:ℤ))
      (original_selected_cubic_Taylor_vertex_map31 A o P hw cf) := by
  let D := inclusion_DR P (W:ℤ)
  let T := (Cubic.selected A o P).flow hw
  have d := (dg_iff T o).mpr (Unsuspend.all_dg (A:=A) (o:=o) (P:=P) cf hw)
  refine ⟨InstanceOf.linear P _ _ _ _ D (fun r _=>strict_quasi (D.linear r)),?_⟩
  exact InstanceOf.taylor P o W (Weight.actual k o W) (filtered_lie P .even (W:ℤ))
    T d.1 d.2 (every_of_same (selected_first A o P hw))

/-- The real forward component argument: odd path ⇒ fixed path ⇒ even
path (by applying the strict restriction; no reflection here!) ⇒ source.
Read the endpoints of the *actual selected Taylor series* at f and g. -/
theorem forward_source_path_from_two_injective_actual_DR_maps31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {W : ℕ}
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
    (inc : ActualMCArrowRecognition31 (S:=arrays P .fixed (W:ℤ))
      (T:=arrays P .odd (W:ℤ)) (straight (inclusion_DR P (W:ℤ))))
    (hinc : Function.Injective (actualSimplicialComponents31 inc.f))
    (tm : ActualMCArrowRecognition31 (S:=weighted k o W) (T:=arrays P .even (W:ℤ))
      (original_selected_cubic_Taylor_vertex_map31 A o P hw cf))
    (htm : Function.Injective (actualSimplicialComponents31 tm.f))
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f g : MvPowerSeries I k}
    (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (path : Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual g))) :
    Weight.Connected o W (Weight.source f) (Weight.source g) := by
  have hW : 3<W := by omega
  let N (t : MvPowerSeries I k) := ((Cubic.selected A o P).geometry.family P).actual t
  let T := (Cubic.selected A o P).flow hw
  have seven : Grid.Sym.Power.Slice.Indexed.Seven (Stokes.augment (Configuration.raw A o P)) o := (Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf)
  let u : Vert P .fixed (W:ℤ) := ⟨oddPoint P (N f),(diagram P (N f) large (selected_square seven large hf)).1⟩
  let v : Vert P .fixed (W:ℤ) := ⟨oddPoint P (N g),(diagram P (N g) large (selected_square seven large hg)).1⟩
  have a : (arrays P .odd (W:ℤ)).Linked (straight (inclusion_DR P (W:ℤ)) u)
      (straight (inclusion_DR P (W:ℤ)) v) := (arrays_iff _ _).mp path
  have fixed := (arrays_iff u v).mpr (reflect_original_recognized_arrow_from_injection_only31 inc hinc a)
  have transported := map_joined P (literal_DR P (W:ℤ)) fixed
  change Joined P .even (W:ℤ) (HigherReconstruction.OddRoof.Taylor.restrict P (oddPoint P (N f))) (HigherReconstruction.OddRoof.Taylor.restrict P (oddPoint P (N g))) at transported
  rw [endpoint_restrict,endpoint_restrict] at transported
  let lf : Left o W k := ⟨Weight.source f,Weight.source_point o hW hf⟩
  let lg : Left o W k := ⟨Weight.source g,Weight.source_point o hW hg⟩
  have vf : evenPoint P (N f)=T.star lf.val :=
    (evaluation_iff T (((Weight.actual k o W).vertices _).mp lf.property).1 _).mp
      (selected_evaluation A o P hw hW hf)
  have vg : evenPoint P (N g)=T.star lg.val :=
    (evaluation_iff T (((Weight.actual k o W).vertices _).mp lg.property).1 _).mp
      (selected_evaluation A o P hw hW hg)
  rw [vf,vg] at transported
  have hit : (arrays P .even (W:ℤ)).Linked
      (original_selected_cubic_Taylor_vertex_map31 A o P hw cf lf)
      (original_selected_cubic_Taylor_vertex_map31 A o P hw cf lg) :=
    (arrays_iff _ _).mp transported
  have eqv := (weighted_iff lf lg).mpr (reflect_original_recognized_arrow_from_injection_only31 tm htm hit)
  exact (component_iff lf lg).mp (Quotient.sound eqv)

#print axioms reflect_original_recognized_arrow_from_injection_only31
#print axioms the_two_specific_maps_are_genuine_DR_instances31
#print axioms forward_source_path_from_two_injective_actual_DR_maps31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
end
