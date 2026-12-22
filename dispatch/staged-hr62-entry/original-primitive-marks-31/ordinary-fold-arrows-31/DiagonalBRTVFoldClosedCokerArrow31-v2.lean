import HigherReconstruction.DiagonalBRTVUnfold
import HigherReconstruction.HHBarCharUpperPiece

/-! An actual closed degree-zero unfolded morphism gives the literal
linear map on the odd d₁-cokernel of the same Fold, before any
homotopy quotient or Orlov comparison. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Fold
open Characteristic.Upper DiagonalCurved DiagonalWeights
universe v
variable {A : Type v} [CommRing A] {F : A}
variable {X Y Z : Probe A (AddMonoidAlgebra.single 1 F)}

def closedArPart31 (f : Ar X Y 0) (n : ℤ) : X.obj.part n →ₗ[A] Y.obj.part n :=
  ((f.val.restrictScalars A).domRestrict (X.obj.part n)).codRestrict _ (by
    intro x
    have h := f.property n x.val x.property
    rw [add_zero] at h
    exact h)

theorem closedArPart31_val (f : Ar X Y 0) (n : ℤ) (x : X.obj.part n) :
    (closedArPart31 f n x).val = f.val x.val := rfl

theorem closedAr31_comm (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) (x : X.space) :
    f.val (X.obj.D x) = Y.obj.D (f.val x) := by
  have h := congrArg (fun z : Ar X Y ((0:ℤ)+1) => z.val x) hf
  change ((H X Y).d 0 f).val x = 0 at h
  rw [hom_apply, DiagonalWeights.twist, if_pos (show (0:ℤ)%2=0 by decide)] at h
  exact (sub_eq_zero.mp h).symm

theorem closedArPart31_d₁ (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) (x : X.obj.part (-1)) :
    closedArPart31 f 0 (d₁ X x) = d₁ Y (closedArPart31 f (-1) x) := by
  apply Subtype.ext
  exact closedAr31_comm f hf x.val

def closedArCok31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) : cok X →ₗ[A] cok Y :=
  (LinearMap.range (d₁ X)).liftQ (R₂:=A) (M₂:=cok Y) (τ₁₂:=RingHom.id A)
    ((LinearMap.range (d₁ Y)).mkQ.comp (closedArPart31 f 0)) (by
      intro x hx
      obtain ⟨y,rfl⟩ := hx
      apply LinearMap.mem_ker.mpr
      change (LinearMap.range (d₁ Y)).mkQ (closedArPart31 f 0 (d₁ X y)) = 0
      rw [closedArPart31_d₁ f hf]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨closedArPart31 f (-1) y,rfl⟩)

theorem closedArCok31_mk (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) (x : X.obj.part 0) :
    closedArCok31 f hf ((LinearMap.range (d₁ X)).mkQ x) =
      (LinearMap.range (d₁ Y)).mkQ (closedArPart31 f 0 x) := rfl

theorem closedArCok31_id (X : Probe A (AddMonoidAlgebra.single 1 F)) :
    closedArCok31 (idP X) (idP_closed X) = (LinearMap.id : cok X →ₗ[A] cok X) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (LinearMap.range (d₁ X)).mkQ_surjective x
  rfl

theorem closedArCok31_comp (g : Ar Y Z 0) (f : Ar X Y 0)
    (hg : (H Y Z).d 0 g = 0) (hf : (H X Y).d 0 f = 0) :
    closedArCok31 (op (zero_add (0:ℤ)) g f) (Piece.closed_product g f hg hf (zero_add (0:ℤ))) =
      (closedArCok31 g hg).comp (closedArCok31 f hf) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (LinearMap.range (d₁ X)).mkQ_surjective x
  rfl

#print axioms closedArPart31_val
#print axioms closedArPart31_d₁
#print axioms closedArCok31
#print axioms closedArCok31_mk
#print axioms closedArCok31_id
#print axioms closedArCok31_comp
end HigherReconstruction.PointRecovery.Morita.Fold
end
