import HigherReconstruction.PeifferIWMatlis
import HigherReconstruction.PeifferMinusFinite

/-! # A threefold NCCR package, stated separately on each side

The BCL, IW and Booth conclusions are stated on the actual h-adjoined
algebra (and on the ordinary side for IW and the dimension bound).
Neither the degree-three simple matrix nor negative finiteness nor a
first/whole-stage comparison is a field.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

open ResidueDual IsLocalRing
variable (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T] [Nontrivial Λ]

structure Inputs where
  transfer : NCCR.Transfer (presentation W)
  bcl : NCCR.Restriction (presentation W) W.words.fragment.q
  dimension : NCCR.GlobalBound k Λ
  E : Type u
  [addE : AddCommGroup E]
  [fieldE : Module k E]
  [baseE : Module T E]
  [scalarE : IsScalarTower k T E]
  [injectE : Module.Injective T E]
  hull : Matlis.Seed k (maximalIdeal T) E
  iw : NCCR.RightMatlisCY T k Λ E
  L : AlgebraDG k
  booth : Booth (full W) L
  period : PeriodUnit L (-2)

attribute [instance] Inputs.addE Inputs.fieldE Inputs.baseE Inputs.scalarE Inputs.injectE

variable [Module.Finite T Λ]
  {R : Type u} [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  {F : Parameter k W.words.fragment.H0 R} {C : ResidueDual.Chart k R}
  {s : (balanced W).Choice} (p : ResidueDual.Chart.Duality F C (Kernel.actions s))

set_option maxHeartbeats 900000 in
def three (i : Inputs W T)
    (roots : Block.RootCondition k)
    (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    ThreeData (presentation W) := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  exact i.transfer.build T residue W.words.fragment.q W.words.fragment.q_surjective roots
    i.bcl i.dimension (NCCR.right_cy T k Λ i.E i.hull residue i.iw)
    (compare W i.booth) i.period (minus_finite W p i.transfer.pres)

#check three
#print axioms three
end HigherReconstruction.PeifferBar.Adjoined

