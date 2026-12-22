import HigherReconstruction.HR67VdBActualGeneratorFirstLetterEquiv
import HigherReconstruction.HR67GZVertexBalancedAction

/-! The same generator array is linear over the actual right action
used for balancing. Its different left action is also retained. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical

universe u
variable {k I X Y : Type u} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]

abbrev VdBActualGeneratorSpace (k I X Y : Type u) := X × (Y × (I → k))

def vdBActualGeneratorModule
    (RX : (I → k) →ₐ[k] Module.End k X) (RY : (I → k) →ₐ[k] Module.End k Y) :
    Module (I → k) (VdBActualGeneratorSpace k I X Y) := by
  letI : Module (I → k) X := Module.compHom X RX.toRingHom
  letI : Module (I → k) Y := Module.compHom Y RY.toRingHom
  infer_instance

theorem vdBActualGeneratorModule_smul
    (RX : (I → k) →ₐ[k] Module.End k X) (RY : (I → k) →ₐ[k] Module.End k Y)
    (s : I → k) (x : VdBActualGeneratorSpace k I X Y) :
    letI := vdBActualGeneratorModule RX RY
    s • x = (RX s x.1, (RY s x.2.1, fun i => s i * x.2.2 i)) := rfl

variable [Fintype I] {B : I → I → Type u} [∀ i j, Finite (B i j)]
  (LX RX : (I → k) →ₐ[k] Module.End k X)
  (LY RY : (I → k) →ₐ[k] Module.End k Y)
  (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))
  (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
  (eta : ∀ i j, VdBActualReverseCorners LY RY i j ≃ₗ[k]
    (VdBActualForwardCorners LX RX i j →ₗ[k] k))

local notation "V" => VdBActualGeneratorSpace k I X Y
local notation "J" => Letter I (VdBChosenArrowIndex B)
local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "F₁" => vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta

theorem vdBActualGeneratorFirstLetter_right_action (s : I → k) (x : V) (a : J) :
    letI := vdBActualGeneratorModule RX RY
    F₁ (s • x) a = s ((Γv).dst a) * F₁ x a := by
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  have hX (z : X) : LX (1 : I → k) z = z :=
    congrArg (fun f : Module.End k X => f z) (map_one LX)
  have hY (z : Y) : LY (1 : I → k) z = z :=
    congrArg (fun f : Module.End k Y => f z) (map_one LY)
  rw [vdBActualGeneratorModule_smul]
  simpa only [vdBActualGeneratorBlockAction, hX, hY, Pi.one_apply, one_mul] using
    (vdBActualGeneratorFirstLetterEquiv_actions LX RX LY RY commX commY basis eta (1 : I → k) s x a)

theorem vdBActualGeneratorFirstLetter_left_action (s : I → k) (x : V) (a : J) :
    letI := vdBActualGeneratorModule LX LY
    F₁ (s • x) a = s ((Γv).src a) * F₁ x a := by
  letI : Module (I → k) V := vdBActualGeneratorModule LX LY
  have hX (z : X) : RX (1 : I → k) z = z :=
    congrArg (fun f : Module.End k X => f z) (map_one RX)
  have hY (z : Y) : RY (1 : I → k) z = z :=
    congrArg (fun f : Module.End k Y => f z) (map_one RY)
  rw [vdBActualGeneratorModule_smul]
  simpa only [vdBActualGeneratorBlockAction, hX, hY, Pi.one_apply, mul_one] using
    (vdBActualGeneratorFirstLetterEquiv_actions LX RX LY RY commX commY basis eta s (1 : I → k) x a)

def vdBActualGeneratorFirstLetterRightEquiv :
    letI := vdBActualGeneratorModule RX RY
    letI := endpointModule (k:=k) (Γv).dst
    V ≃ₗ[I → k] (J → k) := by
  letI : Module (I → k) V := vdBActualGeneratorModule RX RY
  letI : Module (I → k) (J → k) := endpointModule (k:=k) (Γv).dst
  let e : V ≃ₗ[k] (J → k) := F₁
  refine { toEquiv := e.toEquiv, map_add' := map_add e, map_smul' := ?_ }
  intro s x
  funext a
  exact vdBActualGeneratorFirstLetter_right_action LX RX LY RY commX commY basis eta s x a

theorem vdBActualGeneratorFirstLetterRightEquiv_read (x : V) (a : J) :
    letI := vdBActualGeneratorModule RX RY
    letI := endpointModule (k:=k) (Γv).dst
    vdBActualGeneratorFirstLetterRightEquiv LX RX LY RY commX commY basis eta x a = F₁ x a := rfl

#print axioms vdBActualGeneratorModule_smul
#print axioms vdBActualGeneratorFirstLetter_left_action
#print axioms vdBActualGeneratorFirstLetterRightEquiv
#print axioms vdBActualGeneratorFirstLetterRightEquiv_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
