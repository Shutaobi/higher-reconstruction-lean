import HigherReconstruction.HRMarkedCFActualFactorTargetDegree31
import HigherReconstruction.HRMarkedCFOriginalCFOneTargetScalar31
import HigherReconstruction.HRMarkedCFOriginalS2ActualCoeffRefill31
import HigherReconstruction.HRMarkedCFActualRefillPathSigned31

/-! The actual Type-(a) coefficient composition expanded on bidegree
inputs. The full path exponent below is computed from the genuine
differentiated inner degrees; the selected original outside coefficient
is unchanged away from the mark. This is not yet an identification with
the separately ordered parent graph's full signed tensor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

open FaceCensus
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1500000

theorem cfOriginalS2ActualCoeff_refill_signed31 (P : Palette k I) (c : ↥G.arcs → Option I)
    (x : Inputs (Fin F.aerials.card ⊕ Fin F.grounds.card) k I)
    (y : Inputs (Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)) k I)
    (d : Fin F.aerials.card ⊕ Fin F.grounds.card → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) :
    let S := originalInnerCF31 F L h
    let T := originalOuterCF31 F L h
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    let t := originalS2MarkVertex31 F L
    let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
    let xs := cfActualFactorTargetRead31 P S cc.1 x ∘ e
    let ds := cfActualFactorTargetDegree31 S cc.1 d ∘ e
    let rs := cfActualFactorColourList31 T cc.2 t
    cfActualFactorValues31 P T cc.2 (Function.update y t (cfActualFactorValues31 P S cc.1 x)) =
      ∑ j : Fin rs.length → Fin (F.aerials.card+F.grounds.card),
        koszulSign k (cfActualRefillPathExponent31 rs j ds) •
          ((cfActualFactorVertices31 _ _).map (fun v => if v=t then
            cfActualUnsignedRefillPath31 P rs j xs else cfActualFactorTargetRead31 P T cc.2 y v)).prod := by
  dsimp only
  rw [cfOriginalS2ActualCoeff_refill31]
  let S := originalInnerCF31 F L h
  let T := originalOuterCF31 F L h
  let cc := (cfOriginalS2ColourSplit31 F L h I) c
  let t := originalS2MarkVertex31 F L
  let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
  let xs := cfActualFactorTargetRead31 P S cc.1 x ∘ e
  let ds := cfActualFactorTargetDegree31 S cc.1 d ∘ e
  let rs := cfActualFactorColourList31 T cc.2 t
  have ht : ∀ i, Angle.Hom (xs i) (ds i) := fun i =>
    cfActualFactorTargetRead_hom31 P S cc.1 x d hx (e i)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change ((cfActualFactorVertices31 _ _).map (fun v => if v=t then
      cfActualRefillPath31 P rs j xs else cfActualFactorTargetRead31 P T cc.2 y v)).prod =
    koszulSign k (cfActualRefillPathExponent31 rs j ds) •
      ((cfActualFactorVertices31 _ _).map (fun v => if v=t then
        cfActualUnsignedRefillPath31 P rs j xs else cfActualFactorTargetRead31 P T cc.2 y v)).prod
  rw [cfActualRefillPath_signed31 P rs j xs ds ht]
  exact cfOrderedProduct_oneTargetScalar31 _ _ _ _ _
    (cfActualFactorVertices_nodup31 _ _) (cfActualFactorVertices_mem31 t)

#print axioms cfOriginalS2ActualCoeff_refill_signed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
