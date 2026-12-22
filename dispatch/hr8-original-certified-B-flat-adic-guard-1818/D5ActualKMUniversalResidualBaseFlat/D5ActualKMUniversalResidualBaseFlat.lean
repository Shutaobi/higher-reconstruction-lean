import D5ActualKMUniversalResidualBaseRead
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Flat.Basic

/-! Flatness of the original five universal residual charts over the
actual Cartan-base coordinates b₁,…,b₅. The known bare ring equivalence
is checked to be coefficient-linear for that actual base homomorphism. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal
universe u
variable (K : Type u) [CommRing K]

abbrev OriginalResidualBase := MvPolynomial (Fin 5) K
abbrev OriginalResidualPolynomial := MvPolynomial Bool (OriginalResidualBase K)

def originalResidualBScalar (r : Fin 5) : OriginalResidualBase K →+* EAt K r :=
  (eAtCoeff K r).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom

private def separateResidualVariables : EFree K ≃+* OriginalResidualPolynomial K :=
  (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin 5) Bool)).toRingEquiv.trans
    (MvPolynomial.sumRingEquiv K Bool (Fin 5))

private theorem separateResidualVariables_C (k : K) :
    separateResidualVariables K (MvPolynomial.C k) = MvPolynomial.C (MvPolynomial.C k) := by
  change MvPolynomial.sumToIter K Bool (Fin 5)
    (MvPolynomial.rename (Equiv.sumComm (Fin 5) Bool) (MvPolynomial.C k)) = _
  simp only [MvPolynomial.rename_C, MvPolynomial.sumToIter_C]

private theorem separateResidualVariables_B (j : Fin 5) :
    separateResidualVariables K (MvPolynomial.X (.inl j)) = MvPolynomial.C (MvPolynomial.X j) := by
  change MvPolynomial.sumToIter K Bool (Fin 5)
    (MvPolynomial.rename (Equiv.sumComm (Fin 5) Bool) (MvPolynomial.X (.inl j))) = _
  rw [MvPolynomial.rename_X]
  exact MvPolynomial.sumToIter_Xr K Bool (Fin 5) j

def originalResidualPolynomialEquiv (r : Fin 5) :
    letI : Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra
    EAt K r ≃ₐ[OriginalResidualBase K] OriginalResidualPolynomial K := by
  letI : Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra
  let e := (universal_residual_eliminate_U K r).trans (separateResidualVariables K)
  have hs : e.toRingHom.comp (originalResidualBScalar K r) =
      (MvPolynomial.C : OriginalResidualBase K →+* OriginalResidualPolynomial K) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change separateResidualVariables K (universal_residual_eliminate_U K r
        (eAtCoeff K r (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C k)))) =
        MvPolynomial.C (MvPolynomial.C k)
      rw [MvPolynomial.rename_C, universalResidualElim_reads_originalConstant, separateResidualVariables_C]
    · intro j
      change separateResidualVariables K (universal_residual_eliminate_U K r
        (eAtCoeff K r (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j)))) =
        MvPolynomial.C (MvPolynomial.X j)
      rw [MvPolynomial.rename_X, universalResidualElim_reads_originalSome, separateResidualVariables_B]
  exact { e with
    commutes' := fun b => congrArg (fun f : OriginalResidualBase K →+* OriginalResidualPolynomial K => f b) hs }

theorem actualUniversalResidualChart_flat_originalBase (r : Fin 5) :
    letI : Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra
    Module.Flat (OriginalResidualBase K) (EAt K r) := by
  letI : Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra
  letI : Module.Flat (OriginalResidualBase K) (OriginalResidualPolynomial K) :=
    show Module.Flat (OriginalResidualBase K) ((Bool →₀ ℕ) →₀ OriginalResidualBase K) from inferInstance
  exact Module.Flat.of_linearEquiv (originalResidualPolynomialEquiv K r).toLinearEquiv

#print axioms originalResidualPolynomialEquiv
#print axioms actualUniversalResidualChart_flat_originalBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
