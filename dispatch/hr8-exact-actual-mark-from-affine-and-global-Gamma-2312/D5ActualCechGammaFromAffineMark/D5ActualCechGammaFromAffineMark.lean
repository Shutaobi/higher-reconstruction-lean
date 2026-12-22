import D5ActualCechPulledOriginalProjectionGlobal
import D5ActualGlobalMarkedGammaTensorAlgebra
import D5ActualCechSameCoverMarkedGlobal

/-! Construct the actual pulled marked projection and the actual Γ(O)
comparison from the same affine unit and augmented End comparison.
The target projection/mark are outputs. The only target geometry inputs
are the literal inverse affine atlas and the genuine section localities
on that atlas. This can be applied successively to the arc and completion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable (η : NativeActualRelativeSectionUnit g T T')
variable (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
variable (sq : ∀ s : Finset (Fin m), s.Nonempty →
  NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
variable {P : NativeActualCechLocalizedFaces U T}

theorem pulledOriginalMark_andGammaTensor
    (H : NativeActualGlobalHZeroWithRead (NativeActualCechPullbackData.ofAffineUnit η h sq) P)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t))
    {R : Intersection m 0 → CommRingCat.{u}}
    (κ : ∀ s : Intersection m 0, Spec (R s) ⟶ Y) [∀ s, IsOpenImmersion (κ s)]
    (realOpen : ∀ s, nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s = (κ s).opensRange)
    (modLoc : ∀ b : Σ s : Intersection m 0, R s, NativeActualModuleLocalizes (κ b.1).opensRange
      (nativeActualAtlasBasicOpen κ b) (nativeActualChartBasicOpen_le (κ b.1) b.2) T'
      (nativeActualAtlasBasicPowers κ b))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (split : j ≫ p = 𝟙 (nativeStructureModule X)) (mark : p ≫ j = e₀) :
    let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra B RX := aX.toAlgebra
    letI : Algebra A RY := aY.toAlgebra
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    ∃ p' : T' ⟶ nativeStructureModule Y,
      η.pulledUnitInclusion j ≫ p' = 𝟙 (nativeStructureModule Y) ∧
      p' ≫ η.pulledUnitInclusion j = H.ringIso ((1 : A) ⊗ₜ[B] e₀) ∧
        ∃ Γ : (A ⊗[B] RX) ≃ₐ[A] RY, ∀ r : RX, Γ ((1 : A) ⊗ₜ[B] r) = g.appTop.hom r := by
  let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B RX := aX.toAlgebra
  letI : Algebra A RY := aY.toAlgebra
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  obtain ⟨p', split', mark'⟩ := pulledOriginalProjector_exists_globalProjection η h sq H cover κ realOpen modLoc
    j p e₀ split mark
  let e' : End T' := H.ringIso ((1 : A) ⊗ₜ[B] e₀)
  let j' := η.pulledUnitInclusion j
  have scalar (r : RX) : H.ringIso ((1 : A) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T r) =
      nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r) :=
    H.ringIso_reads_global_structure_scalar Q cover overlap r
  let Γ : (A ⊗[B] RX) ≃ₐ[A] RY :=
    nativeActualMarkedGammaTensorAlgebra aX aY H.ringIso j p j' p' e₀ e' split mark split' mark' rfl g scalar
  refine ⟨p', split', mark', Γ, ?_⟩
  intro r
  exact nativeActualMarkedGammaTensorLinear_reads_one aX aY H.ringIso j p j' p' e₀ e'
    split mark split' mark' rfl g r (scalar r)

#print axioms pulledOriginalMark_andGammaTensor
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
