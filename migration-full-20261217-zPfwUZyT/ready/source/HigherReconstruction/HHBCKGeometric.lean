import HigherReconstruction.HHBCKBCLStatement
import HigherReconstruction.HHBCKOrdinaryNCCR

/-! Threefold input without any bar form of BCL or of Matlis duality.
The single BCL theorem is applied after checking each actual h-adjunction
against its free-model hypotheses. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic NCCR NCCR.BCL
open IsLocalRing
universe u
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ]
  [IsScalarTower k T Λ] [IsLocalRing T]

structure NativeInput where
  transfer : Transfer (presentation W)
  third : FiniteQuotient.ThirdProjective Λᵐᵒᵖ
  E : Type u
  [addE : AddCommGroup E]
  [fieldE : Module k E]
  [baseE : Module T E]
  [scalarE : IsScalarTower k T E]
  [injectE : Module.Injective T E]
  hull : Matlis.Seed k (maximalIdeal T) E
  L : AlgebraDG k
  booth : Booth (Adjoined.full W) L
  period : PeriodUnit L (-2)

attribute [instance] NativeInput.addE NativeInput.fieldE NativeInput.baseE
  NativeInput.scalarE NativeInput.injectE

namespace NativeInput
variable {W T} (n : NativeInput W T) (bcl : NativeBCL k)
  (iw : DerivedMatlisCY k Λ T n.E)

def ordinary : OrdinaryNCCR W T :=
  nativeOrdinary W T (Classical.choice (native_on_adjoin W bcl)) n.third n.E n.hull iw
    n.transfer n.L n.booth n.period

include n bcl iw in
theorem localized [Module.Finite T Λ] (roots : Block.RootCondition k)
    (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    Intrinsic.LocalizedAbove (presentation W) 3 ∧ Rebase.NativeDelta (presentation W) 3 :=
  ordinary_three W T (Classical.choice (native_on_adjoin W bcl)) n.third n.E n.hull iw roots residue

#print axioms ordinary
#print axioms localized
end NativeInput
end HigherReconstruction.PeifferBar.Adjoined
end
