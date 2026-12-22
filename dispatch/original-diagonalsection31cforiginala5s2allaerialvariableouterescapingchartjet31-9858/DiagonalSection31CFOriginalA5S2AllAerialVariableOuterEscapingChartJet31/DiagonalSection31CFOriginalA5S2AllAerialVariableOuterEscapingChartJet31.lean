import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingPhaseFDeriv31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Mathlib.Topology.Order.DenselyOrdered
import Batteries.Tactic.OpenPrivate

/-! A smooth chart representative of the original compact codimension
phase agrees through the zero face, to first order, with the same
variable-outer-site raw escaping phase. Only the strictly inward chart
read into the actual labelled ARRTW product is needed. The radius is
the original insertion radius, and no surjectivity or submersion of
a forgetting map is required. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Filter Topology

open private cf31A5OriginalVariableOuterSignedGap_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingGapSmooth31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalVariableOuterEscapingPhase_inwardARRTW31 (e : ↥G.arcs)
    (z : CF31A5VariableOuterAmbient31 F) (U : CFConfPlus31 ℝ b m)
    (hU : cf31DoubleOpenPoint U = cf31A5OriginalVariableOuterDoubled31 F ha hAll z.1 z.2) :
    cf31ARRTWOriginalCodimPhase31 e (cf31ARRTWOpenEllipsoid31 U) =
      cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll z.1 e z.2 := by
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  change cf31PhaseMul (cf31ARRTWPairDirection31 d (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 d)))
    (bar (cf31ARRTWPairDirection31 r (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 r)))) = _
  have hgap (p : CFDoubleOpenPair31 b m) :
      cf31DoubleOpenGap U p = cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 p z.2 := by
    unfold cf31DoubleOpenGap cf31A5OriginalVariableOuterPairGap31
    rw [hU]
  rw [cf31ARRTWOpenPairDirection31,cf31ARRTWOpenPairDirection31,hgap d,hgap r]
  rfl

private theorem cf31A5OriginalVariableOuterEscapingPhase_smoothGapOpen31 {k : WithTop ℕ∞}
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val) :
    let g := cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j
    let Q := {z | 0 < radius (g z)}
    IsOpen Q ∧ ContDiffOn ℝ k
      (fun z : CF31A5VariableOuterAmbient31 F =>
        cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll z.1 e z.2) Q := by
  intro g Q
  let W := CF31A5VariableOuterAmbient31 F
  let S (q : W) := radius (g q)
  have hg : ContDiff ℝ k g :=
    cf31A5OriginalVariableOuterSignedGap_contDiff31 F ha hAll false e.val.1 j
  have hS : ContDiff ℝ k S := (hg.fst.mul hg.fst).add (hg.snd.mul hg.snd)
  have hQ : IsOpen Q := isOpen_Ioi.preimage hS.continuous
  refine ⟨hQ,?_⟩
  have hd (q : W) (hq : q ∈ Q) : S q ≠ 0 := ne_of_gt (show 0 < S q from hq)
  have hC : ContDiff ℝ k (fun _ : W => (2:ℝ)) := contDiff_const
  have hR : ContDiffOn ℝ k (fun q : W =>
      (((g q).1*(g q).1-(g q).2*(g q).2)/S q, (2*(g q).1*(g q).2)/S q)) Q :=
    (((hg.fst.mul hg.fst).sub (hg.snd.mul hg.snd)).contDiffOn.fun_div hS.contDiffOn hd).prodMk
      (((hC.mul hg.fst).mul hg.snd).contDiffOn.fun_div hS.contDiffOn hd)
  refine hR.congr (fun q hq => ?_)
  exact cf31A5OriginalVariableOuterEscapingPhase_rationalRead31 F ha hAll e j he q
    (show 0 < radius (g q) from hq)

theorem cf31A5OriginalVariableOuterEscapingPhase_chartJet31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y) (x : CF31A5InnerAmbient31 F)
    (O : Set (CF31A5VariableOuterAmbient31 F)) (hO : IsOpen O) (hzO : (y,(x,0)) ∈ O)
    (θ : CF31A5VariableOuterAmbient31 F → ℝ × ℝ) (hθ : ContDiffOn ℝ 1 θ O)
    (κ : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))) → ↥(cf31ARRTWOpenEllipsoidClosure31 b m))
    (inward : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      0 < q.val.2.2 → ∃ U : CFConfPlus31 ℝ b m,
        (κ q).val = cf31ARRTWOpenEllipsoid31 U ∧
        cf31DoubleOpenPoint U = cf31A5OriginalVariableOuterDoubled31 F ha hAll q.val.1 q.val.2)
    (read : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      θ q.val = cf31ARRTWOriginalCodimPhase31 e (κ q).val) :
    let z : CF31A5VariableOuterAmbient31 F := (y,(x,0))
    let Θ := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll q.1 e q.2
    θ z = Θ z ∧ fderiv ℝ θ z = fderiv ℝ Θ z := by
  intro z Θ
  let W := CF31A5VariableOuterAmbient31 F
  let P : Set W := {q | 0 < q.2.2}
  let g := cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j
  let Q : Set W := {q | 0 < radius (g q)}
  obtain ⟨hQ,hΘ⟩ := cf31A5OriginalVariableOuterEscapingPhase_smoothGapOpen31 (k:=1) F ha hAll e j he
  have hzero : z ∈ Q := by
    change 0 < radius (cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j z)
    rw [← cf31A5OriginalVariableOuterDirectGap_read31 F ha hAll e j he z]
    exact (cf31A5OriginalVariableOuterEscapingPhase_zero31 F ha hAll y hy e j he x).1.1
  let V := O ∩ Q
  have hV : IsOpen V := hO.inter hQ
  have hzV : z ∈ V := ⟨hzO,hzero⟩
  have hr : Continuous (fun q : W => q.2.2) :=
    (continuous_snd : Continuous (Prod.snd : CF31A5PositiveAmbient31 F → ℝ)).comp continuous_snd
  have hP : IsOpen P := isOpen_Ioi.preimage hr
  have hlim : z ∈ closure (V ∩ P) := by
    apply mem_closure_iff.mpr
    intro U hU hzU
    let a (t : ℝ) : W := (y,(x,t))
    have ha' : Continuous a := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hOpen : IsOpen (a ⁻¹' (U ∩ V)) := (hU.inter hV).preimage ha'
    have h0 : (0:ℝ) ∈ a ⁻¹' (U ∩ V) := ⟨hzU,hzV⟩
    have hc : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by
      rw [closure_Ioi (0:ℝ)]
      exact (show (0:ℝ) ≤ 0 from le_rfl)
    obtain ⟨t,htU,ht⟩ := mem_closure_iff.mp hc (a ⁻¹' (U ∩ V)) hOpen h0
    have hAt : a t ∈ U ∩ V := htU
    exact ⟨a t,hAt.1,⟨hAt.2,ht⟩⟩
  have hin : Set.EqOn θ Θ (V ∩ P) := by
    intro q hq
    have hqO : q ∈ O := hq.1.1
    have hqP : 0 < q.2.2 := hq.2
    let u : ↥(O ∩ ({q : W | 0 ≤ q.2.2} : Set W)) := ⟨q,hqO,hqP.le⟩
    obtain ⟨C,hκ,hraw⟩ := inward u hqP
    calc
      θ q = cf31ARRTWOriginalCodimPhase31 e (κ u).val := read u
      _ = cf31ARRTWOriginalCodimPhase31 e (cf31ARRTWOpenEllipsoid31 C) :=
        congrArg (cf31ARRTWOriginalCodimPhase31 e) hκ
      _ = Θ q := cf31A5OriginalVariableOuterEscapingPhase_inwardARRTW31 F ha hAll e q C hraw
  have A : ContDiffOn ℝ 1 θ V := hθ.mono Set.inter_subset_left
  have B : ContDiffOn ℝ 1 Θ V := hΘ.mono Set.inter_subset_right
  have hjet : Set.EqOn (fderiv ℝ θ) (fderiv ℝ Θ) (V ∩ P) := by
    intro q hq
    have hn : ∀ᶠ t in 𝓝 q, t ∈ V ∩ P := (hV.inter hP).mem_nhds hq
    have hEq : θ =ᶠ[𝓝 q] Θ := Filter.Eventually.mono hn (fun t ht => hin ht)
    exact hEq.fderiv_eq
  let T := V ∩ closure (V ∩ P)
  have hzT : z ∈ T := ⟨hzV,hlim⟩
  have hTV : T ⊆ V := Set.inter_subset_left
  have hPT : V ∩ P ⊆ T := by
    intro q hq
    exact ⟨hq.1,subset_closure hq⟩
  have hTC : T ⊆ closure (V ∩ P) := Set.inter_subset_right
  have hv : θ z = Θ z :=
    (hin.of_subset_closure (A.continuousOn.mono hTV) (B.continuousOn.mono hTV) hPT hTC) hzT
  have hd : fderiv ℝ θ z = fderiv ℝ Θ z :=
    (hjet.of_subset_closure ((A.continuousOn_fderiv_of_isOpen hV le_rfl).mono hTV)
      ((B.continuousOn_fderiv_of_isOpen hV le_rfl).mono hTV) hPT hTC) hzT
  exact ⟨hv,hd⟩

#print axioms cf31A5OriginalVariableOuterEscapingPhase_inwardARRTW31
#print axioms cf31A5OriginalVariableOuterEscapingPhase_chartJet31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
