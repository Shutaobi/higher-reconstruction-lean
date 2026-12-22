import HigherReconstruction.DiagonalJointRepair
import HigherReconstruction.DiagonalJointPoint

/-! # Canonical bracket and characteristic comparison from a filtered tensor contraction -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
open Arity
variable {F : BarArrow X Y}
namespace Contraction
variable (L : Contraction F)
variable {n : ℕ} {a : Op k A} {b : Op k B}

def equiv (p : ℤ) : X.HH p ≃ₗ[k] Y.HH p :=
  F.transfer L.extend L.vertical L.inj L.repair p

def point (p : ℤ) : X.H p ≃ₗ[k] Y.H p :=
  LinearEquiv.ofBijective (F.pointMap p) (L.point_bijective p)

theorem spec {a : X.cycles p} {b : Y.cycles p} (j : F.Joint a.val b.val) :
    L.equiv p (X.cls p a) = Y.cls p b :=
  F.transfer_spec L.extend L.vertical L.inj L.repair j

theorem independent (T : Contraction F) : L.equiv p = T.equiv p := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨a,b,rfl,j⟩ := F.lift_exists L.extend L.vertical x
  exact (L.spec j).trans (T.spec j).symm

theorem bracket (x : X.HH p) (y : X.HH q) :
    L.equiv (p+q) (X.bracket p q x y) = Y.bracket p q (L.equiv p x) (L.equiv q y) :=
  F.transfer_bracket L.extend L.vertical L.inj L.repair x y

theorem chi (x : X.HH p) : L.point p (X.chi p x) = Y.chi p (L.equiv p x) :=
  F.transfer_chi L.extend L.vertical L.inj L.repair x

theorem image (p : ℤ) :
    Submodule.map (L.point p).toLinearMap (LinearMap.range (X.chi p)) = LinearMap.range (Y.chi p) :=
  F.transfer_image L.extend L.vertical L.inj L.repair p

theorem kernel (x : X.HH p) : Y.chi p (L.equiv p x) = 0 ↔ X.chi p x = 0 :=
  F.transfer_kernel L.extend L.vertical L.inj L.repair x (L.point_bijective p).1

#print axioms equiv
#print axioms independent
#print axioms bracket
#print axioms image
#print axioms kernel
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
