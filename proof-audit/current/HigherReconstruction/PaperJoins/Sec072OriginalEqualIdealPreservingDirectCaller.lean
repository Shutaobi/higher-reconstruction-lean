import HigherReconstruction.GKJet
import HigherReconstruction.GWRight

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Weights

open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit
open HigherReconstruction.PCDual.GZ.Jacobi.Chain
open scoped Classical

variable {k J : Type} [Field k] [CharZero k] [Fintype J]

/-- Paper Theorem 7.2 on the actual complete free algebra. The two
potentials have no order-zero or order-one terms and arbitrary higher
coefficients; their closed Jacobian ideals coincide, and their cyclic
difference lies in the closed arrow-ideal times that common ideal.
The same augmented, filtration-preserving automorphism carries the
potential modulo the closed commutator subspace and preserves the
actual original Jacobian ideal. Only Chevalley and Nullstellensatz
remain the named relative inputs. -/
theorem originalEqualIdealAndPreserves72
    (x y : Free k J) (hx : Van 2 x) (hy : Van 2 y)
    (eq : jac (order J) (asFormal x).val = jac (order J) (asFormal y).val)
    (mem : PiNI (order J) (jac (order J) (asFormal x).val)
      ((asFormal y).val - (asFormal x).val))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k) :
    ∃ F : Free k J ≃ₐ[k] Free k J,
      (∀ t, augFree k J (F t) = augFree k J t) ∧
      (∀ n t, Van n (F t) ↔ Van n t) ∧
      CyEq (F x) y ∧
      Jsub (asFormal x).val = (Jsub (asFormal x).val).map F.toLinearMap := by
  have h : JetWitness x y := formal_criterion ch nul (toWord x) (toWord y)
    (vanish_piece x hx 0 (by decide)) (vanish_piece x hx 1 (by decide))
    (vanish_piece y hy 0 (by decide)) (vanish_piece y hy 1 (by decide))
    eq mem
  obtain ⟨F,hc,hF⟩ := tower_preserves x y h eq
  refine ⟨F,augmented F,?_,hc,hF⟩
  intro n t
  rw [←power_iff,(freePres k J).equiv_iff,power_iff]

#print axioms originalEqualIdealAndPreserves72

end HigherReconstruction.PCDual.GZ.Jacobi.Weights
end
