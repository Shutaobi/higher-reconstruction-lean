import HigherReconstruction.JHInput
import HigherReconstruction.PeifferStableMap
import Mathlib.RingTheory.Ideal.Colon

/-! # Finiteness and zero annihilator for the original pre-deletion End

The module is exactly End_R(R × M). The annihilator proof tests the
original free idempotent from Standard.C, not the stable quotient (whose
annihilator need not vanish). The finite-End read uses the same original
chosen pushforward as the MCM witness.
-/

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

open FiniteQuotient

section Faithfulness

universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem originalFree_endScalarRead (r : R) :
    (Standard.C R M).p (((r : R) • (Standard.C R M).e) ((Standard.C R M).j 1)) = r := by
  let C := Standard.C R M
  change C.p (r • C.j (C.p (C.j (1 : R)))) = r
  calc
    _ = r • C.p (C.j (C.p (C.j (1 : R)))) := C.p.map_smul _ _
    _ = r • (1 : R) :=
      congrArg (fun v : R => r • v) ((C.split (C.p (C.j 1))).trans (C.split 1))
    _ = r := mul_one r

theorem originalEnd_annihilator_eq_bot :
    Module.annihilator R (Module.End R (R × M)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro r hr
  let C := Standard.C R M
  have hz : r • C.e = 0 := (Module.mem_annihilator.mp hr) C.e
  have h0 : r = 0 := by
    calc
      r = C.p ((r • C.e) (C.j 1)) := (originalFree_endScalarRead (M := M) r).symm
      _ = 0 := by rw [hz, LinearMap.zero_apply, map_zero]
  exact h0.symm ▸ (⊥ : Ideal R).zero_mem

#print axioms originalFree_endScalarRead
#print axioms originalEnd_annihilator_eq_bot

end Faithfulness

namespace Evidence

open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}

theorem actualOriginalEndFinite (X : Evidence E M) : Module.Finite R (Module.End R (R × M)) := by
  letI : IsNoetherianRing R := noetherian E
  letI : Module.Finite R M := X.input.finite
  letI : Module.Finite R (R × M) := Fibre.McKay.finite_pair
  infer_instance

#print axioms actualOriginalEndFinite

end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
