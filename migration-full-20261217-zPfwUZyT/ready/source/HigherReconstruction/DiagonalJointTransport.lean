import HigherReconstruction.DiagonalJointMap

/-! # Preservation of the actual bracket and the characteristic square -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
variable (F : BarArrow X Y)

variable (e : F.Extend) (v : F.Vertical) (i : Function.Injective F.f) (s : F.Repair)

theorem transfer_spec {a : X.cycles p} {b : Y.cycles p} (j : F.Joint a.val b.val) :
    F.transfer e v i s p (X.cls p a) = Y.cls p b :=
  F.push_cls e v a b j

theorem transfer_bracket (x : X.HH p) (y : X.HH q) :
    F.transfer e v i s (p+q) (X.bracket p q x y) =
      Y.bracket p q (F.transfer e v i s p x) (F.transfer e v i s q y) := by
  obtain ⟨a,b,rfl,j⟩ := F.lift_exists e v x
  obtain ⟨c,d,rfl,l⟩ := F.lift_exists e v y
  rw [X.bracket_mk,F.transfer_spec e v i s (a:=a) (b:=b) j,
    F.transfer_spec e v i s (a:=c) (b:=d) l,Y.bracket_mk]
  exact F.transfer_spec e v i s (F.joint_bracket j l p q)

theorem transfer_chi (x : X.HH p) :
    F.pointMap p (X.chi p x) = Y.chi p (F.transfer e v i s p x) := by
  obtain ⟨a,b,rfl,j⟩ := F.lift_exists e v x
  rw [F.transfer_spec e v i s (a:=a) (b:=b) j]
  exact F.joint_point a b j

include e v i s in
theorem transfer_image (p : ℤ) :
    Submodule.map (F.pointMap p) (LinearMap.range (X.chi p)) = LinearMap.range (Y.chi p) := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(F.transfer_chi e v i s x).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := (F.transfer e v i s p).surjective z
    exact ⟨_,⟨x,rfl⟩,F.transfer_chi e v i s x⟩

theorem transfer_kernel (x : X.HH p) (j : Function.Injective (F.pointMap p)) :
    Y.chi p (F.transfer e v i s p x) = 0 ↔ X.chi p x = 0 := by
  rw [← F.transfer_chi]
  exact ⟨fun h => j (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

#print axioms transfer_spec
#print axioms transfer_bracket
#print axioms transfer_chi
#print axioms transfer_image
#print axioms transfer_kernel
end BarArrow
end HigherReconstruction.Characteristic
end
