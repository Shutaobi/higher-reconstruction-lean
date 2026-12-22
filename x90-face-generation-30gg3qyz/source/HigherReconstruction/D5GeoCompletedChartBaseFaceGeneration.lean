import HigherReconstruction.D5GeoCompletedChartTransport

/-! Original affine-face sections generate their actual pullback after coefficient
change. This is an endomorphism extensionality statement on those sections, not
the existence of a completed chart or a comparison of global endomorphism rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open Module
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

section
variable {T P S : Type u} [CommRing T] [CommRing P] [CommRing S]
  [Algebra T P] [Algebra T S] [Algebra P S] [IsScalarTower T P S]
  {V W : Type u} [AddCommGroup V] [Module T V] [AddCommGroup W] [Module P W]
  (e : P ⊗[T] V ≃ₗ[P] W)

/-- Extend the literal affine restriction: the result sends the image of each
original vector to the image of its original restriction. -/
def faceSectionsLift : S ⊗[T] V ≃ₗ[S] S ⊗[P] W :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange T P S S V).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e)

theorem faceSectionsLift_tmul (s : S) (v : V) :
    faceSectionsLift (S:=S) e (s ⊗ₜ[T] v) =
      s ⊗ₜ[P] e ((1:P) ⊗ₜ[T] v) := by
  simp only [faceSectionsLift,LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul,LinearEquiv.refl_apply]

/-- A linear map out of the changed target sections is determined by the images
of the original restricted vectors, which need not be a basis. -/
theorem extEnd_on_originalFace {f h : End S (S ⊗[P] W)}
    (on : ∀ v : V, f ((1:S) ⊗ₜ[P] e ((1:P) ⊗ₜ[T] v)) =
        h ((1:S) ⊗ₜ[P] e ((1:P) ⊗ₜ[T] v))) : f = h := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (faceSectionsLift (S:=S) e).surjective y
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s v =>
    rw [faceSectionsLift_tmul,show s ⊗ₜ[P] e ((1:P) ⊗ₜ[T] v) =
      s • ((1:S) ⊗ₜ[P] e ((1:P) ⊗ₜ[T] v)) by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,map_smul,on]
end

section
variable {U T P : Type u} [CommRing U] [CommRing T] [CommRing P]
  [Algebra U T] [Algebra U P] [Algebra T P] [IsScalarTower U T P]
  (Z : Type u) [CommRing Z] [Algebra U Z]
  {V W : Type u} [AddCommGroup V] [Module T V] [Module U V] [IsScalarTower U T V]
  [AddCommGroup W] [Module P W] [Module U W] [IsScalarTower U P W]
  (e : P ⊗[T] V ≃ₗ[P] W)

def originalFaceRead : V →ₗ[U] W :=
  (e.toLinearMap.restrictScalars U).comp ((TensorProduct.mk T P V 1).restrictScalars U)

theorem pullRestriction_originalFace (v : V) :
    pullRestriction (B:=U) Z T P (originalFaceRead (U:=U) e)
      ((1:T ⊗[U] Z) ⊗ₜ[T] v) =
      (1:P ⊗[U] Z) ⊗ₜ[P] e ((1:P) ⊗ₜ[T] v) := by
  change pullRestriction (B:=U) Z T P (originalFaceRead (U:=U) e)
    (pullSections (B:=U) Z T V ((1:Z) ⊗ₜ[U] v)) =
      pullSections (B:=U) Z P W ((1:Z) ⊗ₜ[U] originalFaceRead (U:=U) e v)
  exact pullRestriction_tmul (B:=U) Z T P (originalFaceRead (U:=U) e) 1 v

/-- Extensionality on the restriction map in the checked completed End model.
The single geometric input is the *old* affine sections equivalence. -/
theorem extEnd_on_pulledFace {f h : End (P ⊗[U] Z) ((P ⊗[U] Z) ⊗[P] W)}
    (on : ∀ v : V,
      f (pullRestriction (B:=U) Z T P (originalFaceRead (U:=U) e)
        ((1:T ⊗[U] Z) ⊗ₜ[T] v)) =
      h (pullRestriction (B:=U) Z T P (originalFaceRead (U:=U) e)
        ((1:T ⊗[U] Z) ⊗ₜ[T] v))) : f = h := by
  letI : Algebra T (P ⊗[U] Z) := Algebra.compHom (P ⊗[U] Z) (algebraMap T P)
  letI : IsScalarTower T P (P ⊗[U] Z) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply extEnd_on_originalFace (S:=P ⊗[U] Z) e
  intro v
  simpa only [pullRestriction_originalFace (U:=U) Z e] using on v
end

#print axioms faceSectionsLift_tmul
#print axioms extEnd_on_originalFace
#print axioms pullRestriction_originalFace
#print axioms extEnd_on_pulledFace
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
