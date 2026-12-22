import HigherReconstruction.DiagonalBRTVLiteralNativeHomFlatReducedClassEquiv21

/-! Project the already verified 9348 right equivalence to an additive
map. Read the original two factors only at the chosen argument; do not
reconstruct the separately typed native equivalences or compare two
bundled equivalences. -/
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
  let T := DiagonalClasses.H (DiagonalTensor.forget ψ E) (n+1)
  let R₀ := literalNativeHomFlatReducedClassEquiv21 φ ψ Q Q n
  let act (x : V) : T :=
    DiagonalDGA.reduceH ψ E (n+1) (literalNativeHomFlatCohomology21 φ ψ Q Q n x)
  (⟨R₀.toAddMonoidHom, fun x => by
    change literalNativeHomFlatReducedClassEquiv21 φ ψ Q Q n x = act x
    unfold literalNativeHomFlatReducedClassEquiv21
    rfl⟩ : { f : V →+ T // ∀ x : V, f x = act x })

#print axioms literalNativeHomFlatReducedAdditiveMapRead21
end HigherReconstruction.PointRecovery.Morita.Z2
end
