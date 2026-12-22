import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatCohomology21
import HigherReconstruction.DiagonalBRTVNativeAddMonoidFactorProjection21
import HigherReconstruction.DiagonalDGAClasses

/-! The original two right additive factors at the raw diagonal label,
over the same completed scalar map. Establish their pointwise read while
the carriers are still the literal 9321 carriers, with no named Φ or
field-tensor hull object in this declaration. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (H)
open scoped TensorProduct
universe u v w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  {F : A} {k : Type v} {K : Type w} [Field k] [Field K]

def literalNativeHomFlatReducedAdditiveMapRead21
    (φ : k →+* A) (ψ : K →+* B) (Q : Label F) (n : ℤ) :=
  let D := H (castProbe Q) (castProbe Q)
  let Q₁ := literalEntryCoeffLabel21 (algebraMap A B) Q
  let E := H (castProbe Q₁) (castProbe Q₁)
  let V := B ⊗[A] DiagonalClasses.H D (n+1)
  let W := DiagonalClasses.H E (n+1)
  let T := DiagonalClasses.H (DiagonalTensor.forget ψ E) (n+1)
  let e : V ≃ₗ[B] W := literalNativeHomFlatCohomology21 φ ψ Q Q n
  let ρ : W ≃+ T := DiagonalDGA.reduceH ψ E (n+1)
  let R : V →+ T := ρ.toAddMonoidHom.comp e.toAddEquiv.toAddMonoidHom
  (⟨R, fun x => DiagonalClasses.addMonoidHom_comp_apply_of_read21 e.toAddEquiv ρ
    (LinearEquiv.coe_addEquiv_apply e x)⟩ : { f : V →+ T // ∀ x : V, f x = ρ (e x) })

#print axioms literalNativeHomFlatReducedAdditiveMapRead21
end HigherReconstruction.PointRecovery.Morita.Z2
end
