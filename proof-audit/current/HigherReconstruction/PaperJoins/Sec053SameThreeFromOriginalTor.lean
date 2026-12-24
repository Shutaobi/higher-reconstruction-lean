import HigherReconstruction.PaperJoins.Sec053NativeOriginalFiniteFreeTorAndActualAllNegativeFinite
import HigherReconstruction.PaperJoins.Sec053OriginalThreeStageWithoutRoll

noncomputable section
namespace HigherReconstruction.OriginalFiniteTorPC
universe u
variable (T : Type u) [CommRing T] [IsNoetherianRing T]

section SameTransferNoGeometry
open HHPrimitive HHBarMap HHBarMap.DGSide COS
open PeifferBar PeifferBar.Adjoined PeifferBar.NCCR
open PeifferLinear PeifferBridge TwoTerm ResidueDual
variable {k Λ D : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
    [IsLocalRing T] [Module.Finite T Λ]
variable (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

/-- Same actual original transfer, BCL, right dimension and IW/CY
inputs as PeifferThreeData.Transfer.build. No compare W booth and no
period enter the construction. The -1 layer is the already verified
original coefficient theorem, and every lower degree is proved by
ordinary finite free resolutions + published Booth 3.2.4. -/
def sameThreeFromOriginalTor
    (s : NCCR.Transfer (presentation W))
    (bcl : NCCR.Restriction (presentation W) W.words.fragment.q)
    (gd : NCCR.GlobalBound k Λ) (cy : NCCR.RightCY k Λ)
    (roots : Block.RootCondition k)
    (res : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
    (P : ResidueDual.Parameter k W.words.fragment.H0 D)
    (choice : (balanced W).Choice) (p : Coefficients (balanced W) choice P.actions)
    (tor : Booth324OriginalComparison T W s.pres) :
    ThreeData (presentation W) := by
  letI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  exact {
    A := s.J
    M := s.M
    t := s.t
    qi := s.qi
    m := s.m
    coords := s.coords
    fg := fun i hi => finiteAllNegative T W s.pres tor
      (PeifferBar.Adjoined.NoRollStagePC.finiteMinusOfOriginalCoefficient53 W P choice p s.pres) i hi
    above := NCCR.above (presentation W) W.words.fragment.q T res bcl gd
    delta := NCCR.delta (presentation W) W.words.fragment.q T res bcl
      W.words.fragment.q_surjective roots cy }
#print axioms sameThreeFromOriginalTor
end SameTransferNoGeometry
end HigherReconstruction.OriginalFiniteTorPC
end
