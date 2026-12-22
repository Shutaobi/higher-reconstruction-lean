import HigherReconstruction.ExteriorFiniteBasis
import HigherReconstruction.ExteriorRepresentationOnto
import HigherReconstruction.CompletedDiagonalFormal

/-!
# The finite mixed Clifford model is the actual diagonal end algebra

This proves bijectivity of the already constructed algebra map. Its
compatibility with parity and the two differentials gives an explicit
parity-graded chain isomorphism, before the separate absolute Hochschild
comparison and the reduction to the diagonal.
-/

namespace HigherReconstruction.CompletedDiagonalEquiv

open CompletedDiagonalOperators CompletedDiagonalCliffordMap
open ExteriorFiniteBasis ExteriorRepresentationOnto

noncomputable section

variable {R I : Type*} [CommRing R] [Fintype I]

theorem represent_injective (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R)) :
    Function.Injective (represent u H) := by
  classical
  exact injective_of_equal_basis_card (mixedBasis I u H) (exteriorPiBasis R I).end
    (equal_basis_card I) (represent u H).toLinearMap (represent_surjective I u H)

/-- Underlying algebra equivalence, with exactly the original operator map
as its forward direction. -/
def representEquiv (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R)) :
    Mixed u H ≃ₐ[R] Ops R (I → R) :=
  AlgEquiv.ofBijective (represent u H) ⟨represent_injective u H, represent_surjective I u H⟩

@[simp] theorem representEquiv_apply (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R))
    (x : Mixed u H) : representEquiv u H x = represent u H x := rfl

theorem representEquiv_chain (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R))
    (a : Module.Dual R (I → R)) (v : I → R) (x : Mixed u H) :
    delta (factorization a v) (representEquiv u H x) =
      representEquiv u H (CliffordAlgebra.contractLeft (weight u H a v) x) :=
  represent_chain u H a v x

theorem representEquiv_parity (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R))
    (x : Mixed u H) :
    parity (representEquiv u H x) = representEquiv u H (CliffordAlgebra.involute x) :=
  represent_parity u H x

section Actual

open CompletedDiagonalFormal FormalDiagonalHessian

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

/-- Actual ring (S = k[s^{±1}][[z,y]][u^{±1}]) and actual averaged
divided-difference matrix, not a chosen arbitrary isomorphic model. -/
def formalDeltaEquiv (F : MvPowerSeries J (Periodic k)) :
    Mixed period (corr F) ≃ₐ[S k J] Ops (S k J) (V k J) :=
  representEquiv period (corr F)

theorem formalDeltaEquiv_chain (F : MvPowerSeries J (Periodic k)) (x : Mixed period (corr F)) :
    delta (DDelta F) (formalDeltaEquiv F x) =
      formalDeltaEquiv F
        (CliffordAlgebra.contractLeft
          (weight period (corr F) aDot ((period (k := k) (I := J)) • bTuple F)) x) :=
  formal_represent_chain F x

theorem formalDeltaEquiv_parity (F : MvPowerSeries J (Periodic k)) (x : Mixed period (corr F)) :
    parity (formalDeltaEquiv F x) = formalDeltaEquiv F (CliffordAlgebra.involute x) :=
  representEquiv_parity period (corr F) x

end Actual

#print axioms represent_injective
#print axioms representEquiv
#print axioms representEquiv_chain
#print axioms formalDeltaEquiv_chain
#print axioms formalDeltaEquiv_parity

end

end HigherReconstruction.CompletedDiagonalEquiv

