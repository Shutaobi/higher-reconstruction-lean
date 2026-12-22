import D5ActualAffineCBHRepDeltaRawSupport

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u v
variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

def deltaConjHom (g : Aˣ) : A →ₐ[R] A where
  toFun a := (g : A) * a * ((g⁻¹ : Aˣ) : A)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by rw [mul_add, add_mul]
  map_mul' a b := by
    have hi : ((g⁻¹ : Aˣ) : A) * (g : A) = 1 := by simp
    symm
    calc
      _ = (g : A) * a * ((((g⁻¹ : Aˣ) : A) * (g : A)) * (b * ((g⁻¹ : Aˣ) : A))) := by
        simp only [mul_assoc]
      _ = _ := by simp only [hi, one_mul, mul_assoc]
  commutes' r := by
    calc
      _ = algebraMap R A r * ((g : A) * ((g⁻¹ : Aˣ) : A)) := by
        rw [(Algebra.commutes r (g : A)).symm, mul_assoc]
      _ = _ := by simp

theorem deltaConjHom_apply (g : Aˣ) (a : A) :
    deltaConjHom (R := R) g a = (g : A) * a * ((g⁻¹ : Aˣ) : A) :=
  rfl

theorem deltaConjHom_fixes (g : Aˣ) (a : A) (h : (g : A) * a = a * (g : A)) :
    deltaConjHom (R := R) g a = a := by
  rw [deltaConjHom_apply, h, mul_assoc]
  simp

variable {S : Type v} [CommRing S]

theorem preserves_projectors_iff_offBlock (M : Mat S) :
    (∀ v : Option V, M * E S v = E S v * M) ↔
      ∀ i j : Fin 8, rowVertex i ≠ rowVertex j → M i j = 0 := by
  constructor
  · intro h i j hij
    have hji : rowVertex j ≠ rowVertex i := fun hh => hij hh.symm
    have hM := congrArg (fun N : Mat S => N i j) (h (rowVertex i))
    change (M * E S (rowVertex i)) i j = (E S (rowVertex i) * M) i j at hM
    rw [E_eq_blockDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hM
    rw [if_neg hji, if_pos (show rowVertex i = rowVertex i from rfl), mul_zero, one_mul] at hM
    exact hM.symm
  · intro h v
    rw [E_eq_blockDiagonal]
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : rowVertex i = rowVertex j
    · rw [hij]
      by_cases hv : rowVertex j = v
      · rw [if_pos hv, mul_one, one_mul]
      · rw [if_neg hv, mul_zero, zero_mul]
    · rw [h i j hij, zero_mul, mul_zero]

def BlockGauge (S : Type v) [CommRing S] :=
  {g : (Mat S)ˣ // ∀ v : Option V, ((g : (Mat S)ˣ) : Mat S) * E S v = E S v * ((g : (Mat S)ˣ) : Mat S)}

#print axioms deltaConjHom
#print axioms deltaConjHom_fixes
#print axioms preserves_projectors_iff_offBlock
end UniversalDelta
