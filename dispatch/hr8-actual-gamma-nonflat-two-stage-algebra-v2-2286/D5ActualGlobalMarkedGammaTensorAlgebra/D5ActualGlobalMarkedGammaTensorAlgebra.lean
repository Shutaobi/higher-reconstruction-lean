import D5ActualGlobalMarkedGammaTensorLinear

/-! The actual marked Γ(O) comparison is multiplicative and reads the
literal scalar maps on both tensor factors. Its bijectivity comes from
the split corner rather than a flatness claim or a new Stein factor. -/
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

variable (g : Y ⟶ X)
variable (readScalar : ∀ r : chartRing (⊤ : X.Opens),
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  F ((1 : A) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T r) =
    nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r))

include readScalar

private def nativeActualGammaTargetProduct (S : CommRingCat.{u}) (x y : S) : S := x * y

theorem nativeActualMarkedGammaTensorLinear_reads_tmul (b : A) (r : chartRing (⊤ : X.Opens)) :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra B R := aX.toAlgebra
    nativeActualMarkedGammaTensorLinear aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark
      (b ⊗ₜ[B] (r : R)) = nativeActualGammaTargetProduct S (aY b) (g.appTop.hom r) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B R := aX.toAlgebra
  letI : Algebra A S := aY.toAlgebra
  let E := nativeActualMarkedGammaTensorLinear aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark
  have h : b • ((1 : A) ⊗ₜ[B] (r : R)) = b ⊗ₜ[B] (r : R) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change E (b ⊗ₜ[B] (r : R)) = nativeActualGammaTargetProduct S (aY b) (g.appTop.hom r)
  calc
    _ = E (b • ((1 : A) ⊗ₜ[B] (r : R))) := congrArg E h.symm
    _ = b • E ((1 : A) ⊗ₜ[B] (r : R)) := E.map_smul b _
    _ = b • (g.appTop.hom r : S) := congrArg (fun d : S => b • d)
      (nativeActualMarkedGammaTensorLinear_reads_one aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark g r
        (readScalar r))
    _ = _ := rfl

def nativeActualMarkedGammaTensorAlgebra :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra B R := aX.toAlgebra
    letI : Algebra A S := aY.toAlgebra
    (A ⊗[B] R) ≃ₐ[A] S := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B R := aX.toAlgebra
  letI : Algebra A S := aY.toAlgebra
  let E := nativeActualMarkedGammaTensorLinear aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark
  have h (b : A) (r : R) : E (b ⊗ₜ[B] r) = nativeActualGammaTargetProduct S (aY b) (g.appTop.hom r) :=
    nativeActualMarkedGammaTensorLinear_reads_tmul aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark
      g readScalar b r
  refine AlgEquiv.ofLinearEquiv E ?_ ?_
  · change E ((1 : A) ⊗ₜ[B] (1 : R)) = (1 : S)
    simp only [h, nativeActualGammaTargetProduct, map_one, one_mul]
  · apply LinearMap.map_mul_of_map_mul_tmul
    intro b c r t
    change E ((b ⊗ₜ[B] r) * (c ⊗ₜ[B] t)) = E (b ⊗ₜ[B] r) * E (c ⊗ₜ[B] t)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, h, nativeActualGammaTargetProduct, map_mul]
    ac_rfl

theorem nativeActualMarkedGammaTensorAlgebra_reads (b : A) (r : chartRing (⊤ : X.Opens)) :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    let S : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra B R := aX.toAlgebra
    nativeActualMarkedGammaTensorAlgebra aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark g readScalar
      (b ⊗ₜ[B] (r : R)) = nativeActualGammaTargetProduct S (aY b) (g.appTop.hom r) :=
  nativeActualMarkedGammaTensorLinear_reads_tmul aX aY F j p j' p' e₀ e₀' split mark split' mark' readMark
    g readScalar b r

#print axioms nativeActualMarkedGammaTensorLinear_reads_tmul
#print axioms nativeActualMarkedGammaTensorAlgebra
#print axioms nativeActualMarkedGammaTensorAlgebra_reads
end HigherReconstruction.D5ActualAffine
end
