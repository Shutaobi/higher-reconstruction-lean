import HigherReconstruction.NBScalar
import HigherReconstruction.PCWordIso

/-! The actual positive bar terms of Booth's ind-cone, extracted as the
right-e fixed parts of the same ordinary h-word quotient. Not a claim
about derived Hom or the completed quotient. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin
open PCTensor.Bar
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ)

def boothCeScalarRight : R →ₗ[k] M R X :=
  (((corner R X).subtype.comp (scalar R X)).codRestrict (right R X)
    (fun t => (scalar R X t).property.2)).restrictScalars k

theorem boothCeScalarRight_val (r : R) :
    (boothCeScalarRight R X r).val = (scalar R X r).val := rfl

def boothCeRightToCorner : M R X →ₗ[R] C R X :=
  (((LinearMap.mul R Λ).flip X.e).comp (right R X).subtype).codRestrict
    (corner R X) (fun y => by
      change (y.val * X.e) * X.e = y.val * X.e ∧ X.e * (y.val * X.e) = y.val * X.e
      constructor
      · rw [mul_assoc, X.words.he]
      · rw [← mul_assoc, fixesR R X y])

omit [Algebra k R] [IsScalarTower k R Λ] in
theorem boothCeRightToCorner_val (y : M R X) :
    (boothCeRightToCorner R X y).val = y.val * X.e := rfl

variable (hc : Function.Bijective (scalar R X))

def boothCeScalarRead : M R X →ₗ[k] R :=
  (((coefficient R X hc).toLinearMap).comp (boothCeRightToCorner R X)).restrictScalars k

theorem boothCeScalarRead_right (r : R) :
    boothCeScalarRead R X hc (boothCeScalarRight R X r) = r := by
  have eq : boothCeRightToCorner R X (boothCeScalarRight R X r) = scalar R X r := by
    apply Subtype.ext
    rw [boothCeRightToCorner_val, boothCeScalarRight_val]
    exact (scalar R X r).property.1
  change coefficient R X hc (boothCeRightToCorner R X (boothCeScalarRight R X r)) = r
  rw [eq, coefficient_scalar]

theorem boothCeScalarRight_read (y : M R X) :
    (boothCeScalarRight R X (boothCeScalarRead R X hc y)).val = y.val * X.e := by
  exact congrArg Subtype.val (scalar_coefficient R X hc (boothCeRightToCorner R X y))

def boothCeRightFixed : Submodule k X.Q where
  carrier := {z | z * X.i X.e = z}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    exact (add_mul x y _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro a x hx
    exact (smul_mul_assoc a x _).trans (congrArg (a • ·) hx)


#print axioms boothCeScalarRead_right
#print axioms boothCeScalarRight_read
#print axioms boothCeRightFixed
end HigherReconstruction.PCTensor.Words
end
