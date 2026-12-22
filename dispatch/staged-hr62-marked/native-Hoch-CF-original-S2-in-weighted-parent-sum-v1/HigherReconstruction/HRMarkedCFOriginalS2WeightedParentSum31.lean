import HigherReconstruction.HRMarkedCFOriginalS2CleanWeightedCoeff31
import HigherReconstruction.HRMarkedCFOriginalS2ColourChoiceSum31

/-! The original clean measured S2 coefficient as a single finite sum
over the actual reattached outside edges. The scalar and the signed
coefficient both keep their same original labels and measured chart.
This does not identify separately ordered parent Tau tensor signs. -/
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
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000

def originalS2SignedRefillSummand31 (P : Palette k I) (L : F.Labels) (h : F.Clean)
    (c : ↥G.arcs → Option I) (x : Inputs (Fin F.aerials.card ⊕ Fin F.grounds.card) k I)
    (y : Inputs (Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)) k I)
    (d : Fin F.aerials.card ⊕ Fin F.grounds.card → Angle.Pair) :
    (Fin (cfOriginalS2OutsideMarkColours31 F L h ((cfOriginalS2ColourSplit31 F L h I) c).2).length →
        Fin (F.aerials.card+F.grounds.card)) → Exterior k I :=
  let S := originalInnerCF31 F L h
  let T := originalOuterCF31 F L h
  let cc := (cfOriginalS2ColourSplit31 F L h I) c
  let t := originalS2MarkVertex31 F L
  let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
  let xs := cfActualFactorTargetRead31 P S cc.1 x ∘ e
  let ds := cfActualFactorTargetDegree31 S cc.1 d ∘ e
  let rs := cfActualFactorColourList31 T cc.2 t
  fun j => koszulSign k (cfActualRefillPathExponent31 rs j ds) •
    ((cfActualFactorVertices31 _ _).map (fun v => if v=t then
      cfActualUnsignedRefillPath31 P rs j xs else cfActualFactorTargetRead31 P T cc.2 y v)).prod

theorem originalCleanWeightedCoeff_byOriginalArc31 (A : Analytic K k) (h : F.Clean)
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h D.originalLocal31)
    (H : CFRealActualGraphFaceChart31 F h D.originalLocal31 C) (law : CFChartConstMul31 A)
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
    let orient := A.scalar (koszulSign K F.exponent *
      (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h D.originalLocal31 C) : ℤ))
    let W := orient * ((S.weight A * (cfActualFactorOccurrences31 S cc.1 : k)) *
      (T.weight A * (cfActualFactorOccurrences31 T cc.2 : k)))
    (D.originalValue A * (cfOriginalS2ParentOccurrences31 c : k)) •
      cfActualFactorValues31 P T cc.2 (Function.update y t (cfActualFactorValues31 P S cc.1 x)) =
        W • cfOriginalS2OutsideChoiceSum31 F L h
          (fun u => originalS2SignedRefillSummand31 P L h c x y d
            ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u)) := by
  dsimp only
  refine (originalCleanWeightedCoeff_signed31 D A h C H law pull P c x y d hx).trans ?_
  let L := cfActualRealFaceLabels31 F
  let S := originalInnerCF31 F L h
  let T := originalOuterCF31 F L h
  let cc := (cfOriginalS2ColourSplit31 F L h I) c
  let orient := A.scalar (koszulSign K F.exponent *
    (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h D.originalLocal31 C) : ℤ))
  let W := orient * ((S.weight A * (cfActualFactorOccurrences31 S cc.1 : k)) *
    (T.weight A * (cfActualFactorOccurrences31 T cc.2 : k)))
  exact congrArg (fun a : Exterior k I => W • a)
    (cfOriginalS2OutsideColourChoices_sum31 F L h cc.2 (originalS2SignedRefillSummand31 P L h c x y d))

#print axioms originalCleanWeightedCoeff_byOriginalArc31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.CFOriginalS2FaceInputs31
