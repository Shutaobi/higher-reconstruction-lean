import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeScalarDifferential21

/-! The actual original differential on the finite parity slot is
linear over its coefficient ring. Read the literal table differential
by the original chart, then use the checked native coefficient map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (H)
universe u v w z
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] {F : A}

def literalMatrixSlotDifferential21 (Q T : Label F) (n : ℤ) :
    Q.down.size.entries T.down.size A n →ₗ[A] Q.down.size.entries T.down.size A (n+1) :=
  ((equiv (castProbe Q) (castProbe T) (n+1)).toLinearMap.comp
    ((H (castProbe Q) (castProbe T)).d n)).comp
    (equiv (castProbe Q) (castProbe T) n).symm.toLinearMap

variable {k : Type w} [Field k] (φ : k →+* A)

theorem literalMatrixSlotDifferential_native21 (Q T : Label F) (n : ℤ)
    (x : Q.down.size.entries T.down.size A n) :
    literalMatrixFromSlot31 φ Q T (n+1) (literalMatrixSlotDifferential21 Q T n x) =
      ((literal φ F).dg.hom Q T).d n (literalMatrixFromSlot31 φ Q T n x) := by
  let e := equiv (castProbe Q) (castProbe T) n
  let y := e.symm x
  have hy : (chart φ F).e Q T n y = literalMatrixFromSlot31 φ Q T n x :=
    e.apply_symm_apply x
  calc
    _ = (chart φ F).e Q T (n+1) ((H (castProbe Q) (castProbe T)).d n y) := rfl
    _ = ((literal φ F).dg.hom Q T).d n ((chart φ F).e Q T n y) :=
      ((chart φ F).on_d y).symm
    _ = _ := congrArg (((literal φ F).dg.hom Q T).d n) hy

variable {K : Type z} [Field K]

theorem literalMatrixSlotDifferential_coefficient21 (φ : k →+* A)
    (g : A →+* B) (ψ : K →+* B)
    (Q T : Label F) (n : ℤ) (x : Q.down.size.entries T.down.size A n) :
    literalEntryCoeffSlot21 g Q.down.size T.down.size (n+1)
      (literalMatrixSlotDifferential21 Q T n x) =
    literalMatrixSlotDifferential21 (literalEntryCoeffLabel21 g Q) (literalEntryCoeffLabel21 g T) n
      (literalEntryCoeffSlot21 g Q.down.size T.down.size n x) := by
  let Q₁ := literalEntryCoeffLabel21 g Q
  let T₁ := literalEntryCoeffLabel21 g T
  let x₁ := literalEntryCoeffSlot21 g Q.down.size T.down.size n x
  let f₁ := literalEntryCoeffNativeSlot21 g φ ψ Q T
  have h :
      literalMatrixFromSlot31 ψ Q₁ T₁ (n+1) (literalMatrixSlotDifferential21 Q₁ T₁ n x₁) =
      literalMatrixFromSlot31 ψ Q₁ T₁ (n+1)
        (literalEntryCoeffSlot21 g Q.down.size T.down.size (n+1)
          (literalMatrixSlotDifferential21 Q T n x)) := by
    calc
      _ = ((literal ψ (g F)).dg.hom Q₁ T₁).d n (f₁ n (literalMatrixFromSlot31 φ Q T n x)) :=
        literalMatrixSlotDifferential_native21 ψ Q₁ T₁ n x₁
      _ = f₁ (n+1) (((literal φ F).dg.hom Q T).d n (literalMatrixFromSlot31 φ Q T n x)) :=
        literalEntryCoeffNativeSlot_d21 g φ ψ Q T n (literalMatrixFromSlot31 φ Q T n x)
      _ = _ := congrArg (f₁ (n+1)) (literalMatrixSlotDifferential_native21 φ Q T n x).symm
  exact (congrArg (literalMatrixToSlot31 ψ Q₁ T₁ (n+1)) h).symm

#print axioms literalMatrixSlotDifferential21
#print axioms literalMatrixSlotDifferential_native21
#print axioms literalMatrixSlotDifferential_coefficient21

end HigherReconstruction.PointRecovery.Morita.Z2
end
