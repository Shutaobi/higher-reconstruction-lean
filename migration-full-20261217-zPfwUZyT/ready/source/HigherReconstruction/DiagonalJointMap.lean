import HigherReconstruction.DiagonalJointBoundary

/-! # The forced map on Hochschild classes; the defining square on actual cycles -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
variable (F : BarArrow X Y)

variable (e : F.Extend) (v : F.Vertical)
include e v

theorem lift_exists (x : X.HH p) :
    ∃ (a : X.cycles p) (b : Y.cycles p), X.cls p a=x ∧ F.Joint a.val b.val := by
  obtain ⟨a,rfl⟩ := X.cls_surjective p x
  obtain ⟨b,h⟩ := F.cycle_extend e v a
  exact ⟨a,b,rfl,h⟩

def push (x : X.HH p) : Y.HH p :=
  Y.cls p (F.lift_exists e v x).choose_spec.choose

theorem push_cls (a : X.cycles p) (b : Y.cycles p) (j : F.Joint a.val b.val) :
    F.push e v (X.cls p a) = Y.cls p b :=
  F.joint_unique e v (x:=(F.lift_exists e v (X.cls p a)).choose)
    (y:=(F.lift_exists e v (X.cls p a)).choose_spec.choose) (z:=a) (w:=b)
    (F.lift_exists e v (X.cls p a)).choose_spec.choose_spec.2 j
    (F.lift_exists e v (X.cls p a)).choose_spec.choose_spec.1

def pushMap (p : ℤ) : X.HH p →ₗ[k] Y.HH p where
  toFun := F.push e v
  map_add' x y := by
    obtain ⟨a,b,rfl,j⟩ := F.lift_exists e v x
    obtain ⟨c,d,rfl,l⟩ := F.lift_exists e v y
    rw [F.push_cls e v a b j,F.push_cls e v c d l,← map_add,← map_add]
    refine F.push_cls e v _ _ ?_
    intro w
    change b.val (F.f w) + d.val (F.f w) = F.f (a.val w + c.val w)
    rw [j w,l w,map_add]
  map_smul' c x := by
    obtain ⟨a,b,rfl,j⟩ := F.lift_exists e v x
    rw [F.push_cls e v a b j,RingHom.id_apply,← map_smul,← map_smul]
    refine F.push_cls e v _ _ ?_
    intro w
    change c • b.val (F.f w) = F.f (c • a.val w)
    rw [j w,map_smul]

theorem push_bijective (i : Function.Injective F.f) (s : F.Repair) (p : ℤ) :
    Function.Bijective (F.pushMap e v p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,b,rfl,j⟩ := F.lift_exists e v x
    exact F.joint_reflect i s (y:=b) j ((F.push_cls e v a b j).symm.trans hx)
  · intro y
    obtain ⟨b,rfl⟩ := Y.cls_surjective p y
    obtain ⟨a,d,j,hd⟩ := F.cycle_repair i s b
    exact ⟨X.cls p a,(F.push_cls e v _ _ j).trans hd⟩

def transfer (i : Function.Injective F.f) (s : F.Repair) (p : ℤ) : X.HH p ≃ₗ[k] Y.HH p :=
  LinearEquiv.ofBijective (F.pushMap e v p) (F.push_bijective e v i s p)

#print axioms push_cls
#print axioms pushMap
#print axioms transfer
end BarArrow
end HigherReconstruction.Characteristic
end
