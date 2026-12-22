import HigherReconstruction.HRMarkedCFOriginalS2ActualCoeffSigned31
import HigherReconstruction.HRMarkedCFOriginalS2OccurrenceProduct31
import HigherReconstruction.HRMarkedCFOriginalS2CleanSameClosure31

/-! One actually measured original Type-(a) face term. Use the same
original analytic chart, graph closure, row orientation, original
occurrence factors and signed dynamic coefficient row. Pullback of the
original integral remains its explicit analytic input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.CFOriginalS2FaceInputs31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open FaceCensus Motion.Stokes.Configuration RealFace
open Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [OrderClosedTopology K] [T2Space K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} {F : RealFace G} (D : CFOriginalS2FaceInputs31 K F)
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 200000

theorem originalCleanWeightedCoeff_signed31 (A : Analytic K k) (h : F.Clean)
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h D.originalLocal31)
    (H : CFRealActualGraphFaceChart31 F h D.originalLocal31 C)
    (law : CFChartConstMul31 A)
    (pull : D.originalLocal31.integrate (fun x => (D.originalLocal31.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (D.originalLocal31.rows x).det) ∘ H.chart))
    (P : Palette k I) (c : ↥G.arcs → Option I)
    (x : Inputs (Fin F.aerials.card ⊕ Fin F.grounds.card) k I)
    (y : Inputs (Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)) k I)
    (d : Fin F.aerials.card ⊕ Fin F.grounds.card → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) :
    let L := cfActualRealFaceLabels31 F
    let S := originalInnerCF31 F L h
    let T := originalOuterCF31 F L h
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    let t := originalS2MarkVertex31 F L
    let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
    let xs := cfActualFactorTargetRead31 P S cc.1 x ∘ e
    let ds := cfActualFactorTargetDegree31 S cc.1 d ∘ e
    let rs := cfActualFactorColourList31 T cc.2 t
    let orient := A.scalar (koszulSign K F.exponent *
      (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h D.originalLocal31 C) : ℤ))
    (D.originalValue A * (cfOriginalS2ParentOccurrences31 c : k)) •
      cfActualFactorValues31 P T cc.2 (Function.update y t (cfActualFactorValues31 P S cc.1 x)) =
        (orient * ((S.weight A * (cfActualFactorOccurrences31 S cc.1 : k)) *
          (T.weight A * (cfActualFactorOccurrences31 T cc.2 : k)))) •
            (∑ j : Fin rs.length → Fin (F.aerials.card+F.grounds.card),
              koszulSign k (cfActualRefillPathExponent31 rs j ds) •
              ((cfActualFactorVertices31 _ _).map (fun v => if v=t then
                cfActualUnsignedRefillPath31 P rs j xs else cfActualFactorTargetRead31 P T cc.2 y v)).prod) := by
  have hW := originalCleanValue_fromPrintedClosure31 D A h C H law pull
  have hM := cfOriginalS2Occurrences_split31 F (cfActualRealFaceLabels31 F) h c
  have hS := cfOriginalS2ActualCoeff_refill_signed31 F (cfActualRealFaceLabels31 F) h P c x y d hx
  dsimp only at hM hS ⊢
  rw [hW,hM,Nat.cast_mul,hS]
  congr 1
  ring

#print axioms originalCleanWeightedCoeff_signed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.CFOriginalS2FaceInputs31
