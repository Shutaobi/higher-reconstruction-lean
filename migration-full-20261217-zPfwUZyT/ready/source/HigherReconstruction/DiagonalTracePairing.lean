import HigherReconstruction.DiagonalSupertrace

/-!
# Evaluation on the ordinary diagonal is a perfect signed pairing

Matrix units eᵢⱼ detect the (j,i)-entry with sign (−1)^wⱼ.
The formula is inverse on both sides over the actual Laurent coefficient
rings, not just after tensoring with a residue field.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]

abbrev units (R I : Type*) [CommRing R] [Fintype I] :=
  (exteriorPiBasis R I).linearMap (exteriorPiBasis R I)

theorem coeffs_unit {R : Type*} [CommRing R] (i j l m : Leg I) :
    coeffs (units R I (i,j)) l m = if l = i ∧ m = j then (1 : R) else 0 := by
  rw [coeffs,← DiagonalPoint.end_coords,units,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [Prod.mk.injEq,eq_comm]

abbrev dual (k I : Type*) [Field k] [Fintype I] :=
  End (Coeff k I) I →ₗ[S k I] Target k I

def pairing (x : ordinary k I) : dual k I where
  toFun f := str _ _ (x * red k I f)
  map_add' f g := by rw [(red k I).map_add,mul_add,map_add]
  map_smul' a f := by
    change str _ _ (x * changeRing I specialize (a • f)) = a • _
    rw [change_smul,mul_smul_comm,map_smul,smul_S,smul_eq_mul]

theorem pair_apply (x : ordinary k I) (f : End (Coeff k I) I) :
    pairing x f = str _ _ (x * red k I f) := rfl

theorem pair_unit (x : ordinary k I) (i j : Leg I) :
    pairing x (units (S k I) I (i,j)) = twist (len I j) (coeffs x j i) := by
  rw [pair_apply,str_mul,Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [red,change_coeffs,coeffs_unit,if_pos ⟨rfl,rfl⟩,map_one,mul_one]
    · intro a _ h
      rw [red,change_coeffs,coeffs_unit,if_neg (fun p => h p.1),map_zero,mul_zero]
      simp [twist]
    · simp
  · intro a _ h
    apply Finset.sum_eq_zero
    intro c _
    rw [red,change_coeffs,coeffs_unit,if_neg (fun p => h p.2),map_zero,mul_zero]
    simp [twist]
  · simp

def decode (f : dual k I) : ordinary k I :=
  (LinearMap.toMatrixAlgEquiv (exteriorPiBasis (Target k I) I)).symm
    (Matrix.of fun i j => twist (len I i) (f (units (S k I) I (j,i))))

theorem decode_coeffs (f : dual k I) (i j : Leg I) :
    coeffs (decode f) i j = twist (len I i) (f (units (S k I) I (j,i))) := by
  rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply,decode,AlgEquiv.apply_symm_apply,Matrix.of_apply]

theorem decode_pair (x : ordinary k I) : decode (pairing x) = x := by
  apply coeffs_ext
  intro i j
  rw [decode_coeffs,pair_unit]
  unfold twist
  split <;> simp

theorem pair_decode (f : dual k I) : pairing (decode f) = f := by
  apply (units (S k I) I).ext
  rintro ⟨i,j⟩
  rw [pair_unit,decode_coeffs]
  unfold twist
  split <;> simp

#print axioms pair_unit
#print axioms decode_pair
#print axioms pair_decode
end
end HigherReconstruction.DiagonalOrdinary
