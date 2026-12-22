import HigherReconstruction.HRMarkedCFOriginalS2InnerChildState31
import HigherReconstruction.HRMarkedCFOriginalS2InnerRankPrefix31

/-! Single genuine inner original edge in the actual expanded parent
tensor. The only difference from the true child operator phase is
crossing the unchanged total degree of previous original outside
vertices; the target and dual parts have complementary degrees. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1750000

def cfActualFactorArcPhase31 {a n : ℕ} (e : Fin a × (Fin a ⊕ Fin n))
    (r : Option I) (s : Fin a × Option I → ℕ) (d : Fin a ⊕ Fin n → ℤ) : ℤ :=
  let d' := cfActualRankDebit31 d e.2 (axisDegree r)
  axisDegree r + (-axisDegree r) * cfActualRankPrefix31 cfActualFactorRank31 (cfActualFactorTotalDegree31 s d) e.2 +
    (-(1-axisDegree r)) * (cfActualRankPrefix31 cfActualFactorRank31 (cfActualFactorTotalDegree31 s d') (.inl e.1) +
      d' (.inl e.1))

theorem cfOriginalS2InnerBeforeMark_body31 (i : CFOriginalS2InnerAxis31 F L h) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    cfOriginalS2BeforeMarkSum31 F L (total s (cfActualArcBody31 (cfOriginalS2InnerParentArc31 F L h i) r d)) =
      cfOriginalS2BeforeMarkSum31 F L (total s d) := by
  apply cfOriginalS2BeforeMark_extOutside31
  intro v
  have ha : inside F.aerials F.grounds (cfOriginalS2InnerParentArc31 F L h i).2 :=
    (cfRealActualAxis_inside31 F L h i).2
  have he : (cfOriginalS2InnerParentArc31 F L h i).2 ≠ v.val := fun e => v.property (e ▸ ha)
  simp only [total,cfActualArcBody31,if_neg he,sub_zero]

theorem cfOriginalS2InnerOperatorPhase31 (i : CFOriginalS2InnerAxis31 F L h) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    cfActualArcRankCrossSign31 (cfOriginalS2ExpandedAddress31 F L) (cfOriginalS2InnerParentArc31 F L h i) r s d =
      cfActualFactorArcPhase31 ((cfActualInnerFactor31 F L h).factor.edge i) r
        (cfOriginalS2InnerStock31 F L s) (cfOriginalS2InnerBody31 F L d) -
      cfOriginalS2BeforeMarkSum31 F L (total s d) := by
  let a := cfOriginalS2InnerParentArc31 F L h i
  let t := (cfActualInnerFactor31 F L h).factor.edge i
  let R := cfOriginalS2ExpandedAddress31 F L
  let E := cfOriginalS2InnerVertexEquiv31 F L
  let d' := cfActualArcBody31 a r d
  let D := cfOriginalS2InnerBody31 F L d
  let S := cfOriginalS2InnerStock31 F L s
  have hs : (Sum.inl a.1 : Vertex b m) = (E (.inl t.1)).val :=
    (congrArg Sum.inl (cfOriginalS2InnerSource31 F L h i)).trans
      (cfOriginalS2InnerVertex_aerial31 F L t.1).symm
  have ht : a.2 = (E t.2).val := cfOriginalS2InnerTarget_read31 F L h i
  have hd := cfOriginalS2InnerBody_step31 F L h i r d
  have hb := cfOriginalS2InnerBeforeMark_body31 F L h i r s d
  have hIn := cfOriginalS2InnerTotal_read31 F L s d
  have hPost := cfOriginalS2InnerTotal_read31 F L s d'
  have hT : cfActualRankPrefix31 R (total s d) a.2 =
      cfOriginalS2BeforeMarkSum31 F L (total s d) +
        cfActualRankPrefix31 cfActualFactorRank31 (cfActualFactorTotalDegree31 S D) t.2 := by
    rw [ht,cfOriginalS2InnerRankPrefix31 F L _ _,hIn]
  have hS : cfActualRankPrefix31 R (total s d') (.inl a.1) =
      cfOriginalS2BeforeMarkSum31 F L (total s d) +
        cfActualRankPrefix31 cfActualFactorRank31 (cfActualFactorTotalDegree31 S
          (cfActualRankDebit31 D t.2 (axisDegree r))) (.inl t.1) := by
    rw [hs,cfOriginalS2InnerRankPrefix31 F L _ _,hPost,hb,hd]
  have hdS := congrFun hd (Sum.inl t.1)
  change d' (E (.inl t.1)).val = cfActualRankDebit31 D t.2 (axisDegree r) (.inl t.1) at hdS
  rw [← hs] at hdS
  change cfActualArcBody31 a r d (.inl a.1) =
    cfActualRankDebit31 D t.2 (axisDegree r) (.inl t.1) at hdS
  change cfActualArcRankCrossSign31 R a r s d =
    cfActualFactorArcPhase31 t r S D - cfOriginalS2BeforeMarkSum31 F L (total s d)
  simp only [cfActualArcRankCrossSign31,cfActualFactorArcPhase31]
  rw [hT,hS,hdS]
  ring

#print axioms cfOriginalS2InnerBeforeMark_body31
#print axioms cfOriginalS2InnerOperatorPhase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
