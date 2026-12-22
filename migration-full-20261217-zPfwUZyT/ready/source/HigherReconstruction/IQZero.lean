import HigherReconstruction.IQDual
import HigherReconstruction.PeifferNoSummand

/-!
# The M=0 branch has an actual acyclic dg quotient and both coefficient modules vanish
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



section
variable [Subsingleton W.words.fragment.H0]

theorem silent (n : ℤ) : Subsingleton (COS.H (full W) n) := by
  letI := W.acyclic n
  exact (Windows.raw W.cutModel (Windows.signedInternal W) n).symm.injective.subsingleton

theorem small_algebra : Module.Finite k W.words.fragment.H0 :=
  Module.Finite.of_surjective (0 : k →ₗ[k] W.words.fragment.H0)
    (fun _ => ⟨0,Subsingleton.elim _ _⟩)

theorem silent_omega : Subsingleton (Omega k P.R) := by
  letI := small_algebra W
  exact P.chart.omega_zero

def zero_equiv : Represents W P := by
  letI := silent W (-1)
  letI := silent_omega W P
  exact
    { e := LinearEquiv.ofSubsingleton _ _
      left := fun _ _ => Subsingleton.elim _ _
      right := fun _ _ => Subsingleton.elim _ _ }

theorem silent_class :
    Subsingleton P.chart.actions.HH3 ∧
    (∀ x : P.chart.actions.HH3, FixedPhi.cyclic (Subring.center P.R) x = {0}) ∧
    (∀ a : FixedPhi.Actions k k W.words.fragment.H0 W.words.fragment.Hminus,
      Subsingleton a.HH3) := by
  letI := small_algebra W
  exact ⟨P.chart.hh_zero,P.chart.cyclic_zero,W.no_class⟩

#print axioms silent
#print axioms small_algebra
#print axioms silent_omega
#print axioms zero_equiv
#print axioms silent_class
end

open FiniteQuotient FiniteQuotient.Standard

variable {R M : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [Module.Finite R M] (h : IsEmpty (Corner R M)) (D : Pack k ((C R M).A k))

include h in
theorem zero_module (z : Subsingleton M) :
    Subsingleton ((C R M).A k) ∧ (∀ n : ℤ, Subsingleton (COS.H (full ((C R M).data k)) n)) ∧
    Subsingleton (Omega k D.R) ∧ Nonempty (Represents ((C R M).data k) D) ∧
    Subsingleton D.chart.actions.HH3 ∧
    (∀ x : D.chart.actions.HH3, FixedPhi.cyclic (Subring.center D.R) x = {0}) ∧
    Nonempty (R ≃ₐ[k] Module.End R (R × M)) := by
  letI := (Standard.zero_iff k h).mpr z
  exact ⟨inferInstance,silent ((C R M).data k),silent_omega ((C R M).data k) D,⟨zero_equiv ((C R M).data k) D⟩,
    (silent_class ((C R M).data k) D).1,(silent_class ((C R M).data k) D).2.1,⟨Standard.endEquiv k h⟩⟩

#print axioms zero_module

end HigherReconstruction.PeifferBar.Adjoined.Modifying

