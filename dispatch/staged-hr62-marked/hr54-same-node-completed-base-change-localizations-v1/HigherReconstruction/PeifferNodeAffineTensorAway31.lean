import Mathlib.RingTheory.Localization.BaseChange

/-! Principal localization after base change, using the Lean 4.24
pushout-pasting interface and the exact tensor restriction map. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (D A B F : Type*) [CommRing D] [CommRing A] [CommRing B] [CommRing F]
  [Algebra D A] [Algebra D B] [Algebra D F] [Algebra A B] [IsScalarTower D A B]

def literalTensorNodeRestriction31 : F ⊗[D] A →ₐ[F] F ⊗[D] B :=
  Algebra.TensorProduct.map (AlgHom.id F F) (IsScalarTower.toAlgHom D A B)

theorem literalTensorNodeRestriction_tmul31 (f : F) (a : A) :
    literalTensorNodeRestriction31 D A B F (f ⊗ₜ[D] a) =
      f ⊗ₜ[D] (algebraMap A B a) := rfl

/-- The exact common tensor ring is a localization for the tensor
restriction just defined. No flatness is needed for this affine fact. -/
theorem literalTensorNodeRestriction_away31 (t : A) (loc : IsLocalization.Away t B) :
    letI : Algebra (F ⊗[D] A) (F ⊗[D] B) :=
      (literalTensorNodeRestriction31 D A B F).toRingHom.toAlgebra
    IsLocalization.Away ((1 : F) ⊗ₜ[D] t) (F ⊗[D] B) := by
  letI : IsLocalization.Away t B := loc
  let m := literalTensorNodeRestriction31 D A B F
  letI : Algebra (F ⊗[D] A) (F ⊗[D] B) := m.toRingHom.toAlgebra
  letI : Algebra A (F ⊗[D] B) :=
    ((algebraMap B (F ⊗[D] B)).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B (F ⊗[D] B) := .of_algebraMap_eq' rfl
  letI : IsScalarTower A (F ⊗[D] A) (F ⊗[D] B) :=
    .of_algebraMap_eq fun a => by
      change ((1 : F) ⊗ₜ[D] algebraMap A B a) = m ((1 : F) ⊗ₜ[D] a)
      exact (literalTensorNodeRestriction_tmul31 D A B F 1 a).symm
  letI : IsScalarTower D (F ⊗[D] A) (F ⊗[D] B) :=
    .of_algebraMap_eq fun a => ((m.restrictScalars D).commutes a).symm
  letI : IsScalarTower F (F ⊗[D] A) (F ⊗[D] B) :=
    .of_algebraMap_eq fun a => (m.commutes a).symm
  have hbig : Algebra.IsPushout D B F (F ⊗[D] B) := TensorProduct.isPushout'
  have hsmall : Algebra.IsPushout A B (F ⊗[D] A) (F ⊗[D] B) :=
    (Algebra.IsPushout.comp_iff (R := D) (S := A) (R' := F) (T := B)
      (S' := F ⊗[D] A) (T' := F ⊗[D] B)).mp hbig
  have hloc : IsLocalization
      (Algebra.algebraMapSubmonoid (F ⊗[D] A) (Submonoid.powers t)) (F ⊗[D] B) :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers t) B).mpr hsmall.symm
  change IsLocalization.Away (algebraMap A (F ⊗[D] A) t) (F ⊗[D] B)
  simpa only [Algebra.algebraMapSubmonoid_powers] using hloc

#print axioms literalTensorNodeRestriction_tmul31
#print axioms literalTensorNodeRestriction_away31
end HigherReconstruction.ResidueDual.Node.Cech
end
