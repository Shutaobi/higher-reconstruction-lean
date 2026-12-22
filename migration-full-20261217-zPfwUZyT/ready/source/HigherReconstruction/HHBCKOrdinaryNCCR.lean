import HigherReconstruction.HHBCKAdjoin
import HigherReconstruction.HHBCKAbove
import HigherReconstruction.HHBCKOrdinaryExt
import HigherReconstruction.HHBCKNativeLabels
import HigherReconstruction.PeifferOrdNCCR

/-! On the specific h-adjoined algebra, the global bound is an output of
ordinary right third-syzygy projectivity, not even an input about derived
Ext. The only BCL assertion required is categorical full faithfulness for
the actual inclusion; the resulting object is the one used in §5. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.HHPrimitive HigherReconstruction.HHBarMap
  HHBarMap.DGSide COS Rebase Periodic Adjoined IsLocalRing
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  (X : HAdjoin.Data k Λ) [Nontrivial X.words.fragment.H0]
  (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T]
  (ff : (adjoin X).restrictD.FullyFaithful)
  (third : FiniteQuotient.ThirdProjective Λᵐᵒᵖ)
  (E : Type u) [AddCommGroup E] [Module k E] [Module T E] [IsScalarTower k T E]
  [Module.Injective T E] (hull : Matlis.Seed k (maximalIdeal T) E)
  (iw : DerivedMatlisCY k Λ T E)

theorem derived_global (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    (third : FiniteQuotient.ThirdProjective Λᵐᵒᵖ) : DerivedGlobalBound k Λ :=
  (global_iff k Λ).mpr (Ord.bar_bound k Λ third)

def nativeOrdinary (tr : Transfer (presentation X))
    (L : AlgebraDG k) (bh : Booth (Adjoined.full X) L) (per : PeriodUnit L (-2)) :
    OrdinaryNCCR X T where
  transfer := tr
  bcl := linear_restriction X ff
  third := third
  E := E
  hull := hull
  iw := (matlis_iff k Λ T E).mp iw
  L := L
  booth := bh
  period := per

include ff third hull iw in
theorem ordinary_three [Module.Finite T Λ]
    (roots : Block.RootCondition k)
    (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    Intrinsic.LocalizedAbove (presentation X) 3 ∧ NativeDelta (presentation X) 3 := by
  haveI : Module.Finite T X.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T X.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T X.words.fragment.boundaries)
  have r := linear_restriction X ff
  have g := Ord.bar_bound k Λ third
  refine ⟨(Intrinsic.localizedAbove_iff (presentation X) 3).mpr ?_,
    (nativeDelta_iff (presentation X) 3).mpr ?_⟩
  · exact above (presentation X) X.words.fragment.q T residue r g
  · exact delta (presentation X) X.words.fragment.q T residue r X.words.fragment.q_surjective
      roots (right_cy T k Λ E hull residue ((matlis_iff k Λ T E).mp iw))

#print axioms derived_global
#print axioms nativeOrdinary
#print axioms ordinary_three
end HigherReconstruction.PeifferBar.NCCR.BCL
end
