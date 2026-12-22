import HigherReconstruction.IJOrder
import HigherReconstruction.ILParameter
import HigherReconstruction.D5GeoKoszulFrame

/-!
# The modifying generator of §5.2 with no global-dimension assumption
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



/-- Geometric inputs of §5.2. No homological bound on either side of
the endomorphism ring appears here. The hypotheses on R are retained
for the two named duality citations even where the local arguments
only use a smaller subset of them. -/
structure Generator (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] where
  S : Type u
  [ring : CommRing S]
  [localRing : IsLocalRing S]
  [noetherian : IsNoetherianRing S]
  [domain : IsDomain S]
  [quotient : Algebra S R]
  sys : Depth.Parameters S 4
  eqn : Hyp S R
  normal : Height.Normal R
  dim : PrimeGrowth.Three R
  res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))
  singular : ¬ regularSystem (maximalIdeal R)
  small : DimensionAtMostOne (singularPrimes R)
  depth : Depth.AtLeast R (Module.End R (R × M)) 3
  noFree : IsEmpty (Corner R M)

attribute [instance] Generator.ring Generator.localRing Generator.noetherian Generator.domain Generator.quotient

namespace Generator
variable (D : Generator k R M)

include D in
/-- One sequence works simultaneously, by actual retractions inside
the modifying endomorphism ring. Nontriviality is not needed here. -/
theorem sequence :
    ∃ p q r : R, (∀ x ∈ [r,q,p], x ∈ maximalIdeal R) ∧
      Depth.Weak Γ [r,q,p] ∧ Depth.Weak M [r,q,p] ∧
      Depth.Weak (Module.End R M) [r,q,p] := by
  obtain ⟨l,hl,hm,reg,_⟩ := D.depth
  have all := Depth.Trace.retract (Depth.insert R M) _ (Depth.split_end R M) l reg
  have part := Depth.Trace.retract (LinearMap.inr R R M) (LinearMap.snd R R M) rfl l all
  match l with
  | [r,q,p] => exact ⟨p,q,r,hm,reg,part,Odd.Koszul.end_reg _ reg⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

variable [Module.Finite R M]

def locus : Locus R M where
  singular := singularPrimes R
  dim := D.small
  regular := by
    intro q h out
    have reg : regularSystem q := by
      by_contra bad
      exact out ⟨h,bad⟩
    exact free_generator D.eqn D.sys (Depth.generator D.depth) q ((regular_iff_system q).mpr reg)

open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]

abbrev pack := Standard.source k D.locus.generator D.res
abbrev target := Standard.target k D.locus.generator D.res

theorem X_origin :
    ∃ t ∈ maximalIdeal R, D.pack.chart.q (algebraMap R (Stable R M) t) =
      algebraMap (O k) D.pack.R PowerSeries.X :=
  let d := Standard.stableDim k D.locus.generator
  let t := chooseParameter D.res d
  ⟨t.t,t.ht,chosen_X D.res d⟩

theorem largest (x : (C R M).A k) :
    D.target.chart.q x = 0 ↔ x ∈ smallIdeal R ((C R M).A k) :=
  Standard.target_zero k D.locus.generator D.res x

#print axioms sequence
#print axioms locus
#print axioms X_origin
#print axioms largest
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

