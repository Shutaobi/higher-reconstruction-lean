import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneCompatibleDegreePairNegativeOldDt
import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneSameDifferentialTensorFacesOldCompletedBasis
import HigherReconstruction.HRFormsAxis
import HigherReconstruction.HRFormsPointZero

noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
open HigherReconstruction.OddRoof.CompletedInterval
variable (k : Type) [Field k] [CharZero k]
variable {V : Type} [AddCommGroup V] [Module k V]

/-- Evaluate the *actual* Ω₀ factor, the same scalar equivalence used by
the real source/target 0-simplex constructor. -/
def nativePointCutEquiv31 (V : Type) [AddCommGroup V] [Module k V] :
    V ⊗[k] ↥(piece k 0 0) ≃ₗ[k] V :=
  TensorProduct.congr (LinearEquiv.refl k V) (asScalar k) ≪≫ₗ TensorProduct.rid k V

omit [CharZero k] in
theorem nativePointCutPure31 (v : V) (a : piece k 0 0) :
    nativePointCutEquiv31 k V (v ⊗ₜ[k] a) = asScalar k a • v := by
  simp [nativePointCutEquiv31]

/-- The actual form pullback along vertex 1 is old time 0, and
the actual pullback along vertex 0 is old time 1, on all tensor inputs. -/
theorem nativeIntervalFaceCutPointRead31 (u : Fin 2) (x : V ⊗[k] ↥(piece k 1 0)) :
    nativePointCutEquiv31 k V
      ((pullPiece k (fun _ : Fin 1 => u) 0).lTensor V x) =
      ev (if u=0 then (1:k) else 0) ((intervalZeroEquiv31 k).toLinearMap.lTensor V x) := by
  rw [←intervalTensorFaceZeroRead31]
  induction x with
  | zero => simp
  | tmul v a =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,nativePointCutPure31]
    change point k (pull k (fun _ : Fin 1 => u) a.val) • v =
      TensorProduct.rid k V (v ⊗ₜ[k] atVertex k u a.val)
    rw [point_pull]
    simp
  | add a b ha hb => simp only [map_add,ha,hb]

namespace Ops
variable {k} (A : Ops k)

def nativePointWindow31 (x : A.Zero 0) (m : ℕ) : (A.D 1).G m :=
  nativePointCutEquiv31 k ((A.D 1).G m) ((x 0).val m)

theorem nativeIntervalFaceWindowRead31 (u : Fin 2) (z : A.Zero 1) (m : ℕ) :
    A.nativePointWindow31 (A.restrict (fun _ : Fin 1 => u) z) m =
      ev (if u=0 then (1:k) else 0) ((intervalPairRead31 A z).1.val m) := by
  rw [(intervalPairReadCut31 A z m).1]
  exact nativeIntervalFaceCutPointRead31 k u ((z 0).val m)

/-- Equality of the genuine Ω₀ endpoint is precisely equality of the
old polynomial evaluation at each *same* finite scalar window. -/
theorem nativeIntervalFacePointIff31 (u : Fin 2) (z : A.Zero 1) (v : A.Zero 0) :
    A.restrict (fun _ : Fin 1 => u) z = v ↔
      ∀ m : ℕ, ev (if u=0 then (1:k) else 0) ((intervalPairRead31 A z).1.val m) =
        A.nativePointWindow31 v m := by
  constructor
  · intro h m
    rw [←A.nativeIntervalFaceWindowRead31 u z m,h]
  · intro h
    apply (A.pointEquiv).injective
    apply Subtype.ext
    funext m
    apply (nativePointCutEquiv31 k ((A.D 1).G m)).injective
    change A.nativePointWindow31 (A.restrict (fun _ : Fin 1 => u) z) m =
      A.nativePointWindow31 v m
    rw [A.nativeIntervalFaceWindowRead31 u z m,h m]

#print axioms nativeIntervalFaceCutPointRead31
#print axioms Ops.nativeIntervalFaceWindowRead31
#print axioms Ops.nativeIntervalFacePointIff31
end Ops
end HigherReconstruction.HRForms
end
