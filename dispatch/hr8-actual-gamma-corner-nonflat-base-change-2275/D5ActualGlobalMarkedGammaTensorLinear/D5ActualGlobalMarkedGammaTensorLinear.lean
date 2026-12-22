import D5ActualNoncommMarkedCornerTensor
import D5ActualMarkedGammaCornerLinear

/-! The actual Γ(O) comparison induced by the same marked End
comparison. It is a linear isomorphism even for a nonflat original
base change: only the split projector is used for this restriction.
On the original generators 1⊗r it reads the actual scheme map g.appTop. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {T : X.Modules} {T' : Y.Modules}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable (aX : B →+* chartRing (⊤ : X.Opens)) (aY : A →+* chartRing (⊤ : Y.Opens))
variable (F :
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  (A ⊗[B] End T) ≃ₐ[A] End T')
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
variable (j' : nativeStructureModule Y ⟶ T') (p' : T' ⟶ nativeStructureModule Y)
variable (e₀ : End T) (e₀' : End T')
variable (split : j ≫ p = 𝟙 (nativeStructureModule X)) (mark : p ≫ j = e₀)
variable (split' : j' ≫ p' = 𝟙 (nativeStructureModule Y)) (mark' : p' ≫ j' = e₀')
variable (readMark :
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  F ((1 : A) ⊗ₜ[B] e₀) = e₀')

def nativeActualMarkedGammaTensorLinear :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra B R := aX.toAlgebra
    letI : Algebra A S := aY.toAlgebra
    (A ⊗[B] R) ≃ₗ[A] S := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B R := aX.toAlgebra
  letI : Algebra A S := aY.toAlgebra
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  exact nativeActualCornerTensorEquiv F
    (actualMarkedGlobalGammaLiftLinear aX j p) (actualMarkedGlobalGammaReadLinear aX j p)
    (actualMarkedGlobalGammaLiftLinear aY j' p') (actualMarkedGlobalGammaReadLinear aY j' p')
    e₀ e₀' (actualMarkedGlobalGammaLinear_mark aX j p e₀ mark)
    (actualMarkedGlobalGammaLinear_mark aY j' p' e₀' mark') readMark
    (actualMarkedGlobalGammaLinear_split aX j p split) (actualMarkedGlobalGammaLinear_split aY j' p' split')

theorem nativeActualMarkedGammaTensorLinear_reads_one
    (g : Y ⟶ X) (r : chartRing (⊤ : X.Opens))
    (readScalar :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      F ((1 : A) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T r) =
        nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r)) :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B R := aX.toAlgebra
    nativeActualMarkedGammaTensorLinear aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark
        ((1 : A) ⊗ₜ[B] (r : R)) = g.appTop.hom r := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B R := aX.toAlgebra
  letI : Algebra A S := aY.toAlgebra
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  let i := actualMarkedGlobalGammaLiftLinear aX j p
  let i' := actualMarkedGlobalGammaLiftLinear aY j' p'
  let p₁ := actualMarkedGlobalGammaReadLinear aY j' p'
  have hf : F ((1 : A) ⊗ₜ[B] i r) = i' (g.appTop.hom r) := by
    change F ((1 : A) ⊗ₜ[B] actualMarkedGlobalGammaLiftLinear aX j p r) =
      actualMarkedGlobalGammaLiftLinear aY j' p' (g.appTop.hom r)
    rw [actualMarkedGlobalGammaLiftLinear_read aX j p e₀ mark,
      actualMarkedGlobalGammaLiftLinear_read aY j' p' e₀' mark']
    have tm (x y : End T) :
        (1 : A) ⊗ₜ[B] (x * y) = ((1 : A) ⊗ₜ[B] x) * ((1 : A) ⊗ₜ[B] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [tm, map_mul, readScalar, readMark]
  have hRead : p₁ (F ((1 : A) ⊗ₜ[B] i r)) = g.appTop.hom r :=
    (congrArg p₁ hf).trans (actualMarkedGlobalGammaLinear_split aY j' p' split' (g.appTop.hom r))
  simpa only [nativeActualMarkedGammaTensorLinear, nativeActualCornerTensorEquiv_tmul] using hRead

#print axioms nativeActualMarkedGammaTensorLinear
#print axioms nativeActualMarkedGammaTensorLinear_reads_one
end HigherReconstruction.D5ActualAffine
end
