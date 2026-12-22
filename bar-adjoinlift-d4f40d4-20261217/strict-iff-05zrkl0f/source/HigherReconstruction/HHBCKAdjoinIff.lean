import HigherReconstruction.HHBCKAdjoinFinish

/-! §5.3 literal fixed-φ endpoint, with the same named COS envelope. -/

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

include j roots residue residue' in
theorem full_iff_line (E : COS.Envelope i.transfer.M i.transfer.m) :
    fullOver W Z φ ↔ (P.chart.intrinsic Q.chart φ).change.transportEquiv '' a.line = b.line := by
  constructor
  · exact full_to_line (W:=W) (Z:=Z) (φ:=φ) a b
  · intro line
    obtain ⟨p, _, ⟨v⟩⟩ := cyclic_to_minimal
      (W:=W) (T:=T) (i:=i) (roots:=roots) (residue:=residue)
      (Z:=Z) (U:=U) (j:=j) (residue':=residue') (a:=a) (b:=b) (φ:=φ) line
    exact MarkedProjection.full_over (W:=W) (Z:=Z) (φ:=φ) v E

#print axioms full_iff_line
end Modifying
end HigherReconstruction.PeifferBar.Adjoined
end
