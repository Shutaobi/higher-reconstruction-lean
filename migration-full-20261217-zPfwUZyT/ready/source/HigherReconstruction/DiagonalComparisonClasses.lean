import HigherReconstruction.DiagonalStrictProduct
import HigherReconstruction.DiagonalClassProduct

/-!
# The cohomology comparison lands in H End(J)

An arbitrary resolution is fixed. Before η is a quasi-isomorphism by
K-injectivity, and ρ is the theorem of §2. Their quotient-level
linear equivalences give the comparison, evaluated by any lift that
intertwines the chosen η up to boundary.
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
open DiagonalClasses
variable (R : Resolution (evaluated hb)) {n m : ℤ}

abbrev target := maps R.J R.J

theorem strict_closed (x : cycles (endComplex F) n) :
    (maps (evaluated hb) (evaluated hb)).d n ((strict hb).app n x.val) = 0 := by
  rw [(strict hb).comm,show (endComplex F).d n x.val = 0 from x.property,map_zero]

theorem representative (x : cycles (endComplex F) n) :
    ∃ z : cycles (target hb R) n, Represents R ((strict hb).app n x.val) z.val := by
  obtain ⟨z,hz⟩ := lift_exists R _ (strict_closed hb x)
  exact ⟨⟨z,hz.2.1⟩,hz⟩

variable (q : Quasi (rho hb R))

def classes (n : ℤ) : H (endComplex F) n ≃ₗ[Coeff k I] H (target hb R) n :=
  (iso (rho hb R) q n).trans (iso (out R) (out_quasi R) n).symm

include q in
theorem classes_eval (x : cycles (endComplex F) n) (z : cycles (target hb R) n)
    (hz : Represents R ((strict hb).app n x.val) z.val) :
    classes hb R q n (cls (endComplex F) n x) = cls (target hb R) n z := by
  apply (iso (out R) (out_quasi R) n).injective
  rw [classes,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,iso_cls,iso_cls,cls_eq]
  change (rho hb R).app n x.val - (out R).app n z.val ∈ _
  rw [rho_via_strict]
  exact hz.2.2

def identityClass (F : MvPowerSeries I (Periodic k)) : H (endComplex F) 0 :=
  cls (endComplex F) 0 ⟨identity F,identity_closed⟩

include q in
theorem classes_unit : classes hb R q 0 (identityClass F) = idClass R.J := by
  apply classes_eval hb R q ⟨identity F,identity_closed⟩ ⟨one R.J,closed_d _⟩
  exact (strict_one hb).symm ▸ lift_one R

#print axioms representative
#print axioms classes_eval
#print axioms classes_unit
end
end HigherReconstruction.DiagonalComparison
