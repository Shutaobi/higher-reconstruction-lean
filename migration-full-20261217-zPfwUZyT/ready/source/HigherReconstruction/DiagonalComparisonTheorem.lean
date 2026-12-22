import HigherReconstruction.DiagonalComparisonMaps
import HigherReconstruction.DiagonalCechWitness

/-!
# §2: End(Δ) → RHom_L(ΦΔ,ΦΔ), relative to the two derived-category facts

Here the resolution is arbitrary data modelling the target of RHom.
The comparison ρ is defined before any of the premises are introduced.
Both input principles are generic, named propositions:
* ThickYoneda applies to any generated probe in the fixed category;
* RHomHocolim applies to any K-injective target and any direct diagram
  equipped with an underlying telescope witness.
In particular neither an isomorphism on the stages nor a commutative
square nor the statement at Δ itself is a premise.
-/

namespace HigherReconstruction.DiagonalComparison
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalEnd DiagonalCurved DiagonalRight DiagonalResidue DiagonalMixed
open DiagonalDualProbe DiagonalEnriched DiagonalTower DiagonalHom
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
variable [DecidableEq I] (R : Resolution (evaluated hb))

def cech (P : (L hb).Obj) : Witness (levels hb) P :=
  witness (point hb) (deltaProbe F) (fun i : I ⊕ I => X i) (axes I) P
    (DiagonalPhi.phi_hocolim_quasi hb)

theorem generated_stage (h : Nonlinear F) (extY : ThickYoneda (point hb)) (r : ℕ) :
    Quasi ((comparison hb R).leg r) :=
  (extY (deltaRProbe F r) (deltaProbe F) R (dual_layers hb h r)).comp (asHom_quasi F r)

theorem limit_restriction (extH : RHomHocolim (L hb)) :
    Quasi ((levels hb).restriction R.J).toHolim :=
  extH _ _ _ R.localizes (fun P => ⟨cech hb P⟩)

theorem rho_quasi (h : Nonlinear F) (extY : ThickYoneda (point hb))
    (extH : RHomHocolim (L hb)) : Quasi (rho hb R) :=
  comparison_via_tower _ (precompose_holim_quasi F) (rho hb R) (comparison hb R)
    ((levels hb).restriction R.J).toHolim (generated_stage hb R h extY)
    (limit_restriction hb R extH) (strict_square hb R)

#print axioms cech
#print axioms generated_stage
#print axioms limit_restriction
#print axioms rho_quasi
#check rho_quasi
end
end HigherReconstruction.DiagonalComparison
