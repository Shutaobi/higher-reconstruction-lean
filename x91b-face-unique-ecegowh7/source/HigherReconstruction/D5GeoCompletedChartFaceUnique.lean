import HigherReconstruction.D5GeoCompletedChartRealized
import HigherReconstruction.D5GeoCompletedChartBaseFaceGeneration

/-! A single actual affine overlap determines the changed Čech face on the
original restricted sections. Its sections equivalence is the ordinary
affine restriction for the chosen old bundle. Nothing here presupposes a
completed atlas comparison or chooses a new family of sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open Module Cech
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
variable {U : Type u} [CommRing U] (Z : Type u) [CommRing Z] [Algebra U Z]
  {m : ℕ} (T F : Finset (Fin m) → Type u)
  [∀ s, CommRing (T s)] [∀ s, Algebra U (T s)]
  [∀ s, AddCommGroup (F s)] [∀ s, Module (T s) (F s)]
  [∀ s, Module U (F s)] [∀ s, IsScalarTower U (T s) (F s)]
  (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (T s) (F s))
  (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (T s) (F s))
  (ρ : StrictRestrictions (B:=U) (E:=fun s => End (T s) (F s)))
  {n : ℕ} (s : Intersection m (n+1)) (j : Face s.val)
  [Algebra (T (face s j).val) (T s.val)]
  [IsScalarTower U (T (face s j).val) (T s.val)]
  (e : T s.val ⊗[T (face s j).val] F (face s j).val ≃ₗ[T s.val] F s.val)

/-- The old sections restricted along this affine overlap, with the same
coefficient extension and the same 1-tensor as in the completed End model. -/
def faceOriginalImage (v : F (face s j).val) : pulled (U:=U) Z T F s.val :=
  pullRestriction (B:=U) Z (T (face s j).val) (T s.val) (originalFaceRead (U:=U) e)
    ((1:T (face s j).val ⊗[U] Z) ⊗ₜ[T (face s j).val] v)

variable
  (old : ∀ f : End (T (face s j).val) (F (face s j).val), ∀ v,
    originalFaceRead (U:=U) e (f v) = ρ.edges s.val j f (originalFaceRead (U:=U) e v))

include old

theorem faceOperator_on_affine_images
    (f : pulledEnd (U:=U) Z T F (face s j).val) (v : F (face s j).val) :
    faceOperator (U:=U) Z (localEnds (U:=U) Z T F fin proj) ρ s j f
      (faceOriginalImage (U:=U) Z T F s j e v) =
    pullRestriction (B:=U) Z (T (face s j).val) (T s.val) (originalFaceRead (U:=U) e)
      (f ((1:T (face s j).val ⊗[U] Z) ⊗ₜ[T (face s j).val] v)) :=
  (faceOperator_action (U:=U) Z T F fin proj ρ s j (originalFaceRead (U:=U) e)
    old f ((1:T (face s j).val ⊗[U] Z) ⊗ₜ[T (face s j).val] v)).symm

/-- To identify a candidate actual restriction, test only its action on the
images of original sections; no comparison is assumed on the whole chart. -/
theorem faceOperator_unique_of_affine_images
    (f : pulledEnd (U:=U) Z T F (face s j).val) (a : pulledEnd (U:=U) Z T F s.val)
    (on : ∀ v : F (face s j).val,
      a (faceOriginalImage (U:=U) Z T F s j e v) =
      pullRestriction (B:=U) Z (T (face s j).val) (T s.val) (originalFaceRead (U:=U) e)
        (f ((1:T (face s j).val ⊗[U] Z) ⊗ₜ[T (face s j).val] v))) :
    faceOperator (U:=U) Z (localEnds (U:=U) Z T F fin proj) ρ s j f = a := by
  apply extEnd_on_pulledFace (U:=U) Z e
  intro v
  exact (faceOperator_on_affine_images (U:=U) Z T F fin proj ρ s j e old f v).trans (on v).symm

theorem faceOperator_eq_map_of_affine_images
    (a : pulledEnd (U:=U) Z T F (face s j).val →+ pulledEnd (U:=U) Z T F s.val)
    (on : ∀ (f : pulledEnd (U:=U) Z T F (face s j).val) (v : F (face s j).val),
      a f (faceOriginalImage (U:=U) Z T F s j e v) =
      pullRestriction (B:=U) Z (T (face s j).val) (T s.val) (originalFaceRead (U:=U) e)
        (f ((1:T (face s j).val ⊗[U] Z) ⊗ₜ[T (face s j).val] v))) :
    faceOperator (U:=U) (E:=fun t => End (T t) (F t))
      (F:=pulledEnd (U:=U) Z T F) Z (localEnds (U:=U) Z T F fin proj) ρ s j = a := by
  apply AddMonoidHom.ext
  intro f
  exact faceOperator_unique_of_affine_images (U:=U) Z T F fin proj ρ s j e old f (a f) (on f)

#print axioms faceOperator_on_affine_images
#print axioms faceOperator_unique_of_affine_images
#print axioms faceOperator_eq_map_of_affine_images
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
