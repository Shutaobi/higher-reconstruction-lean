import HigherReconstruction.JCRaw

/-!
Read the actual marked h-adjoined zigzag back in the stable End
algebras of the two original modules, not in substituted Jacobi models.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open FiniteQuotient FiniteQuotient.Standard
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {k R U M N : Type} [Field k] [CommRing R] [CommRing U]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module U N]
  [Algebra k R] [Algebra k U] [Module k M] [Module k N]
  [IsScalarTower k R M] [IsScalarTower k U N]

def stableMark (ψ : (C R M).A k ≃ₐ[k] (C U N).A k) : Stable R M ≃ₐ[k] Stable U N :=
  ((actual (T:=R) (M:=M) k).trans ψ).trans (actual (T:=U) (M:=N) k).symm

theorem stableMark_stated (φ : Stable R M ≃ₐ[k] Stable U N) :
    stableMark (stated φ) = φ := by
  ext x
  simp only [stableMark,stated,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]

theorem stated_stableMark (ψ : (C R M).A k ≃ₐ[k] (C U N).A k) :
    stated (stableMark ψ) = ψ := by
  ext x
  simp only [stableMark,stated,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]

variable (z : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)))

def stableInduced : Stable R M ≃ₐ[k] Stable U N :=
  stableMark (induced ((C R M).data k) ((C U N).data k) z)

theorem stableInduced_mk (f : Module.End R M) :
    actual k (stableInduced z (Ideal.Quotient.mk (freeIdeal R M) f)) =
      induced ((C R M).data k) ((C U N).data k) z ((C R M).read k (push f)) := by
  simp only [stableInduced,stableMark,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,actual_mk]

theorem stableInduced_mark_iff (φ : Stable R M ≃ₐ[k] Stable U N) :
    stableInduced z = φ ↔ induced ((C R M).data k) ((C U N).data k) z = stated φ := by
  constructor
  · intro h
    rw [← h,stableInduced,stated_stableMark]
  · intro h
    rw [stableInduced,h,stableMark_stated]

#print axioms stableMark_stated
#print axioms stated_stableMark
#print axioms stableInduced_mk
#print axioms stableInduced_mark_iff
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve

