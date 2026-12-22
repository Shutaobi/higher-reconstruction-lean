import HigherReconstruction.JNClosed
import HigherReconstruction.JBDomain
import HigherReconstruction.ILFrame

/-!
# General NCCR on the equation used at the point

No input order, coefficient map, singularity statement, dimension flag,
factorization, or one-curve hypothesis.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 155000
local notation "S₄" => MvPowerSeries I k


/-- A finite nonfree part with no split free summand; it need not be
indecomposable. The order is MCM and has right global dimension at
most three. Normality is imposed on the given base. -/
structure NCCRData {k I R : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsDomain R] [Fintype I] (_ : Equation k I R)
    (M : Type) [AddCommGroup M] [Module R M] : Prop where
  four : Fintype.card I = 4
  normal : Height.Normal R
  finite : Module.Finite R M
  noFree : IsEmpty (Corner R M)
  depth : Depth.AtLeast R (Module.End R (R × M)) 3
  third : ThirdProjective (Module.End R (R × M))ᵐᵒᵖ

namespace NCCRData
variable (X : NCCRData E M)

def order : letI := noetherian E; Order k R M := by
  letI := noetherian E
  letI := Series.finite_noetherian k I
  letI : IsDomain S₄ := NoZeroDivisors.to_isDomain _
  letI := ambientAlgebra E
  have sys : Depth.Parameters S₄ 4 := by simpa only [X.four] using Series.ambient k I
  exact LowPrime.nccr sys (hyp E) X.normal (residue E) (equation_singular E) X.depth X.third

theorem equation :
    letI := noetherian E
    (show S₄ from X.order.eqn.w) = E.F := rfl

theorem quotient (a : S₄) :
    letI := noetherian E
    E.coords (algebraMap X.order.S R a) = Ideal.Quotient.mk (Ideal.span {E.F}) a :=
  marked E a

def coeff : letI := noetherian E; Algebra k X.order.S := inferInstanceAs (Algebra k S₄)

theorem base :
    letI := noetherian E
    letI : Algebra k X.order.S := X.coeff
    IsScalarTower k X.order.S R := OneCurve.Four.tower E

def action : letI := noetherian E; Module X.order.S M := by
  letI := noetherian E
  exact Module.compHom M (algebraMap X.order.S R)

theorem tower :
    letI := noetherian E
    letI : Module X.order.S M := X.action
    IsScalarTower X.order.S R M := by
  letI := noetherian E
  letI : Module X.order.S M := X.action
  exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable [Module k M] [IsScalarTower k R M]

theorem scalar :
    letI := noetherian E
    letI : Algebra k X.order.S := X.coeff
    letI : Module X.order.S M := X.action
    IsScalarTower k X.order.S M := by
  letI := noetherian E
  letI : Algebra k X.order.S := X.coeff
  letI : Module X.order.S M := X.action
  letI : IsScalarTower k X.order.S R := X.base
  letI : IsScalarTower X.order.S R M := X.tower
  apply IsScalarTower.of_algebraMap_smul
  intro a x
  rw [← IsScalarTower.algebraMap_smul R (algebraMap k X.order.S a) x,
    ← IsScalarTower.algebraMap_apply k X.order.S R,IsScalarTower.algebraMap_smul]

def model :
    letI := noetherian E
    letI := X.finite
    letI : Module X.order.S M := X.action
    X.order.Model := by
  letI := noetherian E
  letI := X.finite
  letI : Module X.order.S M := X.action
  letI : IsScalarTower X.order.S R M := X.tower
  exact X.order.model

#print axioms order
#print axioms equation
#print axioms quotient
#print axioms coeff
#print axioms base
#print axioms action
#print axioms tower
#print axioms scalar
#print axioms model
end NCCRData
end HigherReconstruction.PeifferBar.Adjoined.Modifying

