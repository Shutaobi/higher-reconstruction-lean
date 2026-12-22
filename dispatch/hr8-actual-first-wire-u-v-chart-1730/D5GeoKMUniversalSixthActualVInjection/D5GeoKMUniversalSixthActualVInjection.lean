import D5GeoKMUniversalSixthActualElimination

/-! The literal V-open inclusion on the actual universal sixth
principal ring is schematically dense. We prove injectivity through the
same polynomial elimination ring, not by assuming the completed pullback
is a domain or by dropping the original parameter marking. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private def oldUZeroEval : OldUBase K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun _ => 0)

private theorem oldUZeroEval_V : oldUZeroEval K (oldUV K) = 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem oldUZeroEval_Pu : oldUZeroEval K (oldUPu K) = 1 := by
  rw [oldUPu, map_prod]
  apply Finset.prod_eq_one
  intro j _
  simp only [oldULambda, map_add, map_one, map_mul, oldUZeroEval_V, mul_zero, add_zero]

private theorem oldUZeroEval_H : oldUZeroEval K (oldUH K) = 1 := by
  rw [oldUH, map_add, map_one, map_mul, map_pow, oldUZeroEval_V]
  norm_num

theorem oldUBase_PuH_ne_zero : oldUPu K * oldUH K ≠ 0 := by
  intro h
  have hz : oldUZeroEval K (oldUPu K * oldUH K) = 0 := by rw [h, map_zero]
  rw [map_mul, oldUZeroEval_Pu, oldUZeroEval_H, mul_one] at hz
  exact one_ne_zero hz

private theorem oldUBasePuH_powers_regular :
    Submonoid.powers (oldUPu K * oldUH K) ≤ nonZeroDivisors (OldUBase K) := by
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (oldUBase_PuH_ne_zero K))

theorem oldUBasePuH_isDomain : IsDomain (OldUBasePuH K) :=
  IsLocalization.isDomain_localization (oldUBasePuH_powers_regular K)

theorem oldUBasePuHRead_injective : Function.Injective (oldUBasePuHRead K) :=
  IsLocalization.injective (S := OldUBasePuH K) (oldUBasePuH_powers_regular K)

theorem oldUBasePuH_V_ne_zero : oldUBasePuHRead K (oldUV K) ≠ 0 := by
  intro h
  have h0 : oldUBasePuHRead K (oldUV K) = oldUBasePuHRead K 0 := by
    rw [map_zero]
    exact h
  exact (MvPolynomial.X_ne_zero OldUParam.v) (oldUBasePuHRead_injective K h0)

variable [CharZero K]

abbrev OldUPrincipalV := Localization.Away (oldUBaseToPu K (oldUV K))

def oldUPrincipalVRead : OldUPrincipal K →+* OldUPrincipalV K := algebraMap _ _

theorem oldUPrincipalVRead_injective : Function.Injective (oldUPrincipalVRead K) := by
  intro a b h
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := OldUPrincipalV K)
    (oldUBaseToPu K (oldUV K)) h
  apply (oldUPuEliminationEquiv K).injective
  letI := oldUBasePuH_isDomain K
  have hh := congrArg (oldUPuEliminationEquiv K) hn
  simp only [map_mul, map_pow, oldUPuElimination_read] at hh
  exact mul_left_cancel₀ (pow_ne_zero n (oldUBasePuH_V_ne_zero K)) hh

#print axioms oldUBase_PuH_ne_zero
#print axioms oldUBasePuH_isDomain
#print axioms oldUBasePuHRead_injective
#print axioms oldUBasePuH_V_ne_zero
#print axioms oldUPrincipalVRead_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
