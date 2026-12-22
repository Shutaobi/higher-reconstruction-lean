import HigherReconstruction.ContactHKREulerLeibniz
import HigherReconstruction.ContactNormalizedBarWords

/-! The degree-zero Euler derivation descends to the same normalized
arity-one tensor quotient as the full algebraic bar cochains. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal.NormalizedBar

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def reducedEuler : Aug k (Exterior k I) →ₗ[k] Exterior k I :=
  (scalars k (Exterior k I)).liftQ (euler P) (by
    rw [scalars, Submodule.span_le]
    intro x hx
    have E : x = 1 := Set.mem_singleton_iff.mp hx
    subst x
    exact euler_unit P)

theorem reducedEuler_norm (x : Exterior k I) : reducedEuler P (norm x) = euler P x := rfl

def tensorEuler : Word k (Exterior k I) 1 →ₗ[k] Exterior k I :=
  PiTensorProduct.lift ((MultilinearMap.ofSubsingleton k
    (Aug k (Exterior k I)) (Exterior k I) (0 : Fin 1)) (reducedEuler P))

theorem tensorEuler_word (w : Fin 1 → Exterior k I) :
    tensorEuler P (letterTensor w) = euler P (w 0) := by
  rw [tensorEuler,letterTensor,PiTensorProduct.lift.tprod]
  rfl

theorem tensorEuler_period (n : ℤ) :
    tensorEuler P (letterTensor (fun _ => period k n • (1:Exterior k I))) =
      (n:k) • (period k n • (1:Exterior k I)) := by
  rw [tensorEuler_word,euler_on_period]

#print axioms reducedEuler_norm
#print axioms tensorEuler_period
end HigherReconstruction.ContactFormal.HKR
