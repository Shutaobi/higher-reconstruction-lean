import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingChartFaceIntegral31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundFactorTransport31
import HigherReconstruction.DiagonalSection31CFOrderedSlotIndex31
import HigherReconstruction.DiagonalSection31ActualRealChartDomain31

/-! The same original all-aerial S₂ face, in the normalized two-ground
section. The outer factor is the genuine zero-dimensional ground
factor, transported by its ordered rank section. The inner coefficient
uses the original ordered slot frame and its real chart measure. The
outward Koszul factor is the frozen one; a local order sign can be
included without changing the zero. The native chart comparison is
still an input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration MeasureTheory

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

/-- The actual codimension cardinal is exactly the number of
tangential slots of the inner chart, with no outer slot when the
outer chamber consists of two grounds. -/
theorem cf31A5OriginalTwoGroundFaceSlotCount31
    (hAll : F.aerials = Finset.univ) (hTwo : m-F.grounds.card+1 = 2) :
    G.arcs.card = 2*(F.aerials.card-1)+F.grounds.card := by
  have hc := F.dimension
  have ha : F.aerials.card = b+1 := by rw [hAll,Finset.card_univ,Fintype.card_fin]
  have hOuter : F.outerdim = 0 := by
    unfold RealFace.outerdim
    simp only [ha,hTwo,Nat.sub_self,mul_zero,zero_add]
  rw [hOuter,Nat.add_zero] at hc
  unfold RealFace.innerdim at hc
  rw [ha] at hc ⊢
  omega

/-- Literal inner slot in the frozen printed order. -/
def cf31A5OriginalTwoGroundFaceSlot31
    (hAll : F.aerials = Finset.univ) (hTwo : m-F.grounds.card+1 = 2) :
    Fin G.arcs.card ≃ Slot (F.aerials.card-1) F.grounds.card :=
  (Fin.castOrderIso (cf31A5OriginalTwoGroundFaceSlotCount31 F hAll hTwo)).toEquiv.trans
    (cf31OrderedSlotEquiv (F.aerials.card-1) F.grounds.card).symm

open scoped Classical in
def cf31A5OriginalTwoGroundFaceTangent31
    (hAll : F.aerials = Finset.univ) (hTwo : m-F.grounds.card+1 = 2)
    (s : Fin G.arcs.card) : CF31A5VariableOuterAmbient31 F :=
  (0,(Pi.single (cf31A5OriginalTwoGroundFaceSlot31 F hAll hTwo s) 1,0))

theorem cf31A5OriginalTwoGroundChartFaceIntegral_escapeZero31
    (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)
    (hTwo : m-F.grounds.card+1 = 2)
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (O : Set (CF31A5VariableOuterAmbient31 F)) (hO : IsOpen O)
    (θ : ↥G.arcs → CF31A5VariableOuterAmbient31 F → ℝ × ℝ)
    (hθ : ContDiffOn ℝ 1 (θ e) O)
    (κ : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))) → ↥(cf31ARRTWOpenEllipsoidClosure31 b m))
    (inward : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      0 < q.val.2.2 → ∃ U : CFConfPlus31 ℝ b m,
        (κ q).val = cf31ARRTWOpenEllipsoid31 U ∧
        cf31DoubleOpenPoint U = cf31A5OriginalVariableOuterDoubled31 F ha hAll q.val.1 q.val.2)
    (read : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      θ e q.val = cf31ARRTWOriginalCodimPhase31 e (κ q).val)
    (B : Set (CF31A5InnerAmbient31 F)) (hB : MeasurableSet B)
    (hPatch : ∀ x ∈ B, (cf31A5OriginalTwoGroundRankSites31 F,(x,0)) ∈ O)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (permutationSign : ℝ) :
    let y := cf31A5OriginalTwoGroundRankSites31 F
    let v := cf31A5OriginalTwoGroundFaceTangent31 F hAll hTwo
    ∫ x in B ∩ actualRealChartDomain31 (F.aerials.card-1) F.grounds.card,
      (BarCoderivation.koszulSign ℝ F.exponent * permutationSign) *
        (cf31A5OriginalVariableOuterChartFaceMatrix31 F θ edges (y,(x,0)) v).det
          ∂(actualRealSlotVolume31 (F.aerials.card-1) F.grounds.card) = 0 := by
  intro y v
  let Y := CF31A5VariableOuterSites31 F
  let X := CF31A5InnerAmbient31 F
  let ν := (cf31OriginalFactorVolume31 Factor.ground).map (cf31A5OriginalTwoGroundFactorToSites31 F)
  let μ := actualRealSlotVolume31 (F.aerials.card-1) F.grounds.card
  let D : Set X := B ∩ actualRealChartDomain31 (F.aerials.card-1) F.grounds.card
  let P : Set (Y × X) := ({y} : Set Y) ×ˢ D
  let f (p : Y × X) := (BarCoderivation.koszulSign ℝ F.exponent * permutationSign) *
    (cf31A5OriginalVariableOuterChartFaceMatrix31 F θ edges (p.1,(p.2,0)) v).det
  have hD : MeasurableSet D := hB.inter (actualRealChartDomain_measurable31 _ _)
  have hP : MeasurableSet P := (measurableSet_singleton y).prod hD
  have hz (p : Y × X) (hp : p ∈ P) : StrictMono p.1 ∧ (p.1,(p.2,0)) ∈ O := by
    have hy : p.1 = y := Set.mem_singleton_iff.mp hp.1
    rw [hy]
    exact ⟨cf31A5OriginalTwoGroundRankSites_strict31 F,hPatch p.2 hp.2.1⟩
  have hZero : (∫ p in P, f p ∂(ν.prod μ)) = 0 :=
    cf31A5OriginalVariableOuterChartFaceIntegral_escapeZero31 F ha hAll e j he O hO θ hθ
      κ inward read ν μ P hP hz edges (fun _ => v) (by intro p hp s; rfl)
      (fun _ => BarCoderivation.koszulSign ℝ F.exponent * permutationSign)
  have hν : ν = MeasureTheory.Measure.dirac y := cf31A5OriginalTwoGroundFactorVolume_map31 F
  have hμ : ν.prod μ = μ.map (Prod.mk y) :=
    (congrArg (fun w : MeasureTheory.Measure Y => w.prod μ) hν).trans
      (MeasureTheory.Measure.dirac_prod (ν:=μ) y)
  have hj : MeasurableEmbedding (Prod.mk y : X → Y × X) :=
    { injective := fun _ _ h => congrArg Prod.snd h
      measurable := measurable_prodMk_left
      measurableSet_image' := by
        intro s hs
        have eq : (Prod.mk y : X → Y × X) '' s = ({y} : Set Y) ×ˢ s := by
          ext p
          constructor
          · rintro ⟨x,hx,rfl⟩
            exact ⟨Set.mem_singleton y,hx⟩
          · intro hp
            exact ⟨p.2,hp.2,Prod.ext (Set.mem_singleton_iff.mp hp.1).symm rfl⟩
        rw [eq]
        exact (measurableSet_singleton y).prod hs }
  have hpre : (Prod.mk y : X → Y × X) ⁻¹' P = D := by
    ext x
    constructor
    · exact fun hx => hx.2
    · exact fun hx => ⟨Set.mem_singleton y,hx⟩
  have hread :
      (∫ p in P, f p ∂(ν.prod μ)) = ∫ x in D, f (y,x) ∂μ := by
    rw [hμ,hj.setIntegral_map f P,hpre]
  change (∫ x in D, f (y,x) ∂μ) = 0
  exact hread.symm.trans hZero

#print axioms cf31A5OriginalTwoGroundFaceSlotCount31
#print axioms cf31A5OriginalTwoGroundChartFaceIntegral_escapeZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
