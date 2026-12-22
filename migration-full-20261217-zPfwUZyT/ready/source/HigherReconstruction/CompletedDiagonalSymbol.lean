import HigherReconstruction.CompletedDiagonalEquiv

/-!
# The mixed exterior symbols calculate the true end differential

The implemented cycle product in KoszulWick can now be read on the
underlying completed diagonal End algebra after applying this explicit
linear symbol. This is not the subsequent reduction modulo (a).
-/
namespace HigherReconstruction.CompletedDiagonalSymbol

open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalEquiv

noncomputable section

variable {R I : Type*} [CommRing R] [Fintype I]

def endSymbol (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R)) :
    Ops R (I → R) ≃ₗ[R] Ext R (Pair R (I → R)) :=
  (representEquiv u H).symm.toLinearEquiv.trans (KoszulWick.symbol (mixedBilin u H))

theorem endSymbol_chain (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R))
    (a : Module.Dual R (I → R)) (v : I → R) (t : Ops R (I → R)) :
    endSymbol u H (delta (factorization a v) t) =
      contract (weight u H a v) (endSymbol u H t) := by
  obtain ⟨x, rfl⟩ := (representEquiv u H).surjective t
  rw [representEquiv_chain]
  change KoszulWick.symbol (mixedBilin u H)
      ((representEquiv u H).symm (representEquiv u H
        (CliffordAlgebra.contractLeft (weight u H a v) x))) =
    contract (weight u H a v)
      (KoszulWick.symbol (mixedBilin u H) ((representEquiv u H).symm (representEquiv u H x)))
  simp only [AlgEquiv.symm_apply_apply, KoszulWick.symbol_contract, KoszulWick.c]

theorem endSymbol_product (u : R) (H : Module.Dual R (I → R) →ₗ[R] (I → R))
    (L : List (KoszulWick.DualPair R (Pair R (I → R))))
    (d : ∀ x, KoszulWick.rows x L = mixedBilin u H x) (t s : Ops R (I → R)) :
    endSymbol u H (t * s) = KoszulWick.mix L (endSymbol u H t) (endSymbol u H s) := by
  change KoszulWick.symbol (mixedBilin u H) ((representEquiv u H).symm (t * s)) =
    KoszulWick.mix L
      (KoszulWick.symbol (mixedBilin u H) ((representEquiv u H).symm t))
      (KoszulWick.symbol (mixedBilin u H) ((representEquiv u H).symm s))
  rw [map_mul, KoszulWick.product_symbol _ L d]

section Actual

open CompletedDiagonalFormal FormalDiagonalHessian

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

theorem formal_endSymbol_chain (F : MvPowerSeries J (Periodic k))
    (t : Ops (S k J) (V k J)) :
    endSymbol period (corr F) (delta (DDelta F) t) =
      contract (weight period (corr F) aDot ((period (k := k) (I := J)) • bTuple F))
        (endSymbol period (corr F) t) :=
  endSymbol_chain _ _ _ _ t

end Actual

#print axioms endSymbol_chain
#print axioms endSymbol_product
#print axioms formal_endSymbol_chain

end

end HigherReconstruction.CompletedDiagonalSymbol

