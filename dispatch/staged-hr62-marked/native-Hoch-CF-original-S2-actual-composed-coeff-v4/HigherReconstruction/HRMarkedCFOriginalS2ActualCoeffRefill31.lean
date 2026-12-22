import HigherReconstruction.HRMarkedCFActualFactorValuesRefill31
import HigherReconstruction.HRMarkedCFOriginalS2MarkedGround31
import HigherReconstruction.HRMarkedCFOriginalS2ColourSplit31

/-! Coefficient composition on the two genuine factors of the selected
original CF Type-(a) face, using the same graph colour split and the
actual quotient's insertion vertex. Its Leibniz sum is now on exactly
those two factors, with the inner values in their original order. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

open FaceCensus
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)

abbrev originalInnerCF31 := (cfActualInnerFactor31 F L h).factor
abbrev originalOuterCF31 := (cfActualOutsideFactor31 F L h).factor
abbrev originalS2MarkVertex31 :
    Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1) :=
  .inr (cfOriginalS2MarkedGround31 F L)

theorem cfOriginalS2ActualCoeff_refill31 (P : Palette k I) (c : ↥G.arcs → Option I)
    (x : Inputs (Fin F.aerials.card ⊕ Fin F.grounds.card) k I)
    (y : Inputs (Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1)) k I) :
    let S := originalInnerCF31 F L h
    let T := originalOuterCF31 F L h
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    let t := originalS2MarkVertex31 F L
    let xs := cfActualFactorTargetRead31 P S cc.1 x ∘
      (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
    let rs := cfActualFactorColourList31 T cc.2 t
    cfActualFactorValues31 P T cc.2 (Function.update y t (cfActualFactorValues31 P S cc.1 x)) =
      ∑ j : Fin rs.length → Fin (F.aerials.card+F.grounds.card),
        ((cfActualFactorVertices31 _ _).map (fun v => if v=t then
          cfActualRefillPath31 P rs j xs else cfActualFactorTargetRead31 P T cc.2 y v)).prod := by
  let S := originalInnerCF31 F L h
  let T := originalOuterCF31 F L h
  let cc := (cfOriginalS2ColourSplit31 F L h I) c
  let t := originalS2MarkVertex31 F L
  dsimp only
  rw [cfActualFactorValues_index31 P S cc.1 x]
  exact cfActualFactorValues_refill31 P T cc.2 y t
    (cfActualFactorTargetRead31 P S cc.1 x ∘
      (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm)

#print axioms cfOriginalS2ActualCoeff_refill31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
