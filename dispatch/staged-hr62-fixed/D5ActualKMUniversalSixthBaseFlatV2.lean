import D5GeoKMUniversalSixthActualElimination
import D5ActualLocalizationFlatBasic
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The original sixth chart is flat over the very same polynomial ring
in the five ordered b_i as the residual charts. The checked
elimination reads the old V,Z and b_i before inverting P_u H. The
coefficient map is the literal original one, not merely a k-algebra map. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

abbrev OriginalSixthBase := MvPolynomial (Fin 5) K
abbrev OriginalSixthPolynomial := MvPolynomial Bool (OriginalSixthBase K)

def oldUSixthBScalar : OriginalSixthBase K →+* OldUBase K :=
  (MvPolynomial.rename OldUParam.root).toRingHom

private def sixthVarSplit : OldUParam ≃ (Bool ⊕ Fin 5) where
  toFun
    | .v => .inl false
    | .z => .inl true
    | .root i => .inr i
  invFun
    | .inl false => .v
    | .inl true => .z
    | .inr i => .root i
  left_inv := by intro p; cases p <;> rfl
  right_inv := by
    intro q
    cases q with
    | inl b => cases b <;> rfl
    | inr i => rfl

def oldUBase_polynomial_over_originalB :
    letI : Algebra (OriginalSixthBase K) (OldUBase K) := (oldUSixthBScalar K).toAlgebra
    OldUBase K ≃ₐ[OriginalSixthBase K] OriginalSixthPolynomial K := by
  letI : Algebra (OriginalSixthBase K) (OldUBase K) := (oldUSixthBScalar K).toAlgebra
  let e := (MvPolynomial.renameEquiv K sixthVarSplit).toRingEquiv.trans
    (MvPolynomial.sumRingEquiv K Bool (Fin 5))
  have h : e.toRingHom.comp (oldUSixthBScalar K) =
      (MvPolynomial.C : OriginalSixthBase K →+* OriginalSixthPolynomial K) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change MvPolynomial.sumToIter K Bool (Fin 5)
        (MvPolynomial.rename sixthVarSplit (MvPolynomial.rename OldUParam.root (MvPolynomial.C k))) =
        MvPolynomial.C (MvPolynomial.C k)
      simp only [MvPolynomial.rename_C, MvPolynomial.sumToIter_C]
    · intro i
      change MvPolynomial.sumToIter K Bool (Fin 5)
        (MvPolynomial.rename sixthVarSplit (MvPolynomial.rename OldUParam.root (MvPolynomial.X i))) =
        MvPolynomial.C (MvPolynomial.X i)
      simp only [MvPolynomial.rename_X, sixthVarSplit, Equiv.coe_fn_mk, MvPolynomial.sumToIter_Xr]
  exact { e with
    commutes' := fun a => congrArg (fun f : OriginalSixthBase K →+* OriginalSixthPolynomial K => f a) h }

theorem oldUBase_flat_actualB :
    letI : Algebra (OriginalSixthBase K) (OldUBase K) := (oldUSixthBScalar K).toAlgebra
    Module.Flat (OriginalSixthBase K) (OldUBase K) := by
  letI : Algebra (OriginalSixthBase K) (OldUBase K) := (oldUSixthBScalar K).toAlgebra
  letI : Module.Flat (OriginalSixthBase K) (OriginalSixthPolynomial K) :=
    show Module.Flat (OriginalSixthBase K) ((Bool →₀ ℕ) →₀ OriginalSixthBase K) from inferInstance
  exact Module.Flat.of_linearEquiv (oldUBase_polynomial_over_originalB K).toLinearEquiv

variable [CharZero K]

def oldUPuBScalar : OriginalSixthBase K →+* OldUPrincipal K :=
  (oldUBaseToPu K).comp (oldUSixthBScalar K)

/-- Abstract the scalar tower from the concrete localization carrier:
the default Ore smul on the concrete carrier is not the choice of
Algebra.toSMul expected by of_algebraMap_eq. Prove the statement with
the actual composite algebra before specializing its carrier. -/
private theorem sixthFlat_of_localized_algebra
    {B R L : Type*} [CommRing B] [CommRing R] [CommRing L] [Algebra R L]
    (q : B →+* R) (p : Submonoid R) [IsLocalization p L]
    (flat : letI : Algebra B R := q.toAlgebra; Module.Flat B R) :
    letI : Algebra B L := ((algebraMap R L).comp q).toAlgebra
    Module.Flat B L := by
  letI : Algebra B R := q.toAlgebra
  letI : Algebra B L := ((algebraMap R L).comp q).toAlgebra
  letI : IsScalarTower B R L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat B R := flat
  letI : Module.Flat R L := actualLocalizationRing_flat R L p
  exact actualFlat_through_algebra B R L

theorem oldUPrincipal_flat_actualB :
    letI : Algebra (OriginalSixthBase K) (OldUPrincipal K) := (oldUPuBScalar K).toAlgebra
    Module.Flat (OriginalSixthBase K) (OldUPrincipal K) := by
  let B := OriginalSixthBase K
  let R := OldUBase K
  let L := OldUBasePuH K
  letI : Algebra B L := ((oldUBasePuHRead K).comp (oldUSixthBScalar K)).toAlgebra
  letI : Module.Flat B L :=
    sixthFlat_of_localized_algebra (L:=L) (oldUSixthBScalar K)
      (Submonoid.powers (oldUPu K * oldUH K)) (oldUBase_flat_actualB K)
  letI : Algebra B (OldUPrincipal K) := (oldUPuBScalar K).toAlgebra
  let e : OldUPrincipal K ≃ₐ[B] L :=
    { oldUPuEliminationEquiv K with
      commutes' := fun b => oldUPuElimination_read K ((oldUSixthBScalar K) b) }
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

#print axioms oldUBase_polynomial_over_originalB
#print axioms oldUBase_flat_actualB
#print axioms oldUPrincipal_flat_actualB
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
