import HigherReconstruction.HHBCKDataLift
import HigherReconstruction.HHBCKNoAR
import HigherReconstruction.ITOrbit

/-! §5.3, lines 2314–2345, on the actual h-adjoined quotients.
Input the two one-sided NCCR comparisons and the transported cyclic
line equality, not a window zigzag, simple matrix, or full morphism. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic HHBarMap HHBarMap.DGSide IsLocalRing
open PeifferLinear PeifferBridge TwoTerm ResidueDual ResidueDual.Series
open D5Contact.Formal.Geometry
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 150000

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T] [IsNoetherianRing T] [Module.Finite T Λ]
  (i : Inputs W T) (roots : Block.RootCondition k)
  (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))

def directStage : COS.ThreeData (presentation W) := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  exact i.transfer.build T residue W.words.fragment.q W.words.fragment.q_surjective roots
    i.bcl i.dimension (NCCR.right_cy T k Λ i.E i.hull residue i.iw)
    (compare W i.booth) i.period (minus_finite_direct W T i.transfer.pres)

theorem direct_transfer :
    stageTransfer W (directStage W T i roots residue) = i.transfer := rfl

namespace Modifying
variable [IsAdicComplete (maximalIdeal T) T]
  {Γ : Type u} [Ring Γ] [Algebra k Γ] [Nontrivial Γ]
  (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (U : Type u) [CommRing U] [Algebra k U] [Algebra U Γ] [IsScalarTower k U Γ]
  [IsLocalRing U] [IsNoetherianRing U] [Module.Finite U Γ]
  (j : Inputs Z U) (residue' : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))
  {P : Pack k W.words.fragment.H0} {Q : Pack k Z.words.fragment.H0}
  (a : Modifying.Represents W P) (b : Modifying.Represents Z Q)
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

include roots residue residue' in
theorem cyclic_to_minimal
    (line : (P.chart.intrinsic Q.chart φ).change.transportEquiv '' a.line = b.line) :
    ∃ p : COS.Zigzag (window W) (window Z),
      (∀ x, windowH0 Z (p.equiv 0 x) = φ (windowH0 W x)) ∧
      Nonempty (MarkedProjection W Z φ i.transfer j.transfer p) := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  obtain ⟨p,mark⟩ := (a.first b φ).mpr line
  refine ⟨p,mark,?_⟩
  have lift := window_to_minimal W Z φ
    (directStage W T i roots residue) (directStage Z U j roots residue')
    roots T residue p mark
  rw [direct_transfer,direct_transfer] at lift
  exact lift

#print axioms directStage
#print axioms direct_transfer
#print axioms cyclic_to_minimal
end Modifying
end HigherReconstruction.PeifferBar.Adjoined
end
