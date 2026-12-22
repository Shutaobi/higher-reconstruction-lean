import HigherReconstruction.ITOrbit
import HigherReconstruction.PeifferFiniteOmega

/-!
# Finite ordinary algebra annihilates the actual degree −1 group and every representative
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000

open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)



namespace Represents
variable {W P} (p : Represents W P) [Module.Finite k W.words.fragment.H0]

include p in
theorem finite_odd : Subsingleton (COS.H (full W) (-1)) := by
  letI := P.chart.omega_zero
  exact p.e.injective.subsingleton

theorem finite_line : p.line = {0} := by
  rcases subsingleton_or_nontrivial W.words.fragment.H0 with u|v
  · exact p.vanishes
  let s := Classical.choice (balanced W).choices_exist
  exact (p.change_sections p s s).trans (P.chart.cyclic_zero _)

variable {Γ : Type u} [Ring Γ] [Algebra k Γ] {Z : HAdjoin.Data k Γ}
  {Q : Pack k Z.words.fragment.H0} (q : Represents Z Q)
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

theorem finite_pair :
    (P.chart.intrinsic Q.chart φ).change.transportEquiv '' p.line = q.line := by
  letI : Module.Finite k Z.words.fragment.H0 :=
    Module.Finite.of_surjective φ.toLinearMap φ.surjective
  letI := Q.chart.hh_zero
  rw [p.finite_line,q.finite_line,Set.image_singleton]
  exact congrArg (fun x => ({x} : Set Q.chart.actions.HH3)) (Subsingleton.elim _ _)

#print axioms finite_odd
#print axioms finite_line
#print axioms finite_pair
end Represents
end HigherReconstruction.PeifferBar.Adjoined.Modifying

