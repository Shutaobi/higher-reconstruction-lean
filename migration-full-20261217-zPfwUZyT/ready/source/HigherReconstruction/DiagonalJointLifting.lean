import HigherReconstruction.DiagonalJointArrow

/-!
# The two acyclic-kernel tests for extension and straightening

These intermediate cochain-level conditions are used for the proof.
They are not assertions of equivalence on cohomology.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
variable (F : BarArrow X Y)

def Extend : Prop := ∀ {p : ℤ} {a : Op k A}, Form g p a →
  ∃ b : Op k B, Form h p b ∧ F.Joint a b

def Vertical : Prop := ∀ {p : ℤ} {b : Op k B}, Form h p b → Y.diff p b = 0 →
  F.Joint 0 b → ∃ d : Op k B, Form h (p-1) d ∧ F.Joint 0 d ∧ Y.diff (p-1) d = b

def Repair : Prop := ∀ {p : ℤ} {b : Op k B} {a : Op k A}, Form h p b →
  F.Joint a (Y.diff p b) → ∃ (x : Op k A) (d : Op k B),
    Form g p x ∧ Form h (p-1) d ∧ F.Joint x (b - Y.diff (p-1) d)

theorem cycle_extend (e : F.Extend) (v : F.Vertical) (x : X.cycles p) :
    ∃ y : Y.cycles p, F.Joint x.val y.val := by
  obtain ⟨b,hb,j⟩ := e (p:=p) (a:=x.val) x.property.1
  have h := F.joint_diff j p
  rw [show X.diff p x.val=0 from x.property.2] at h
  obtain ⟨d,hd,k,r⟩ := v (Y.diff_form hb) (Y.diff_square p b) h
  rw [add_sub_cancel_right] at hd r
  refine ⟨⟨b-d,hb.sub hd,?_⟩,?_⟩
  · change Y.diff p (b-d) = 0
    rw [map_sub,r,sub_self]
  · intro w
    change b (F.f w) - d (F.f w) = _
    rw [j w,k w,LinearMap.zero_apply,map_zero,sub_zero]

theorem cycle_repair (i : Function.Injective F.f) (s : F.Repair) (y : Y.cycles p) :
    ∃ (x : X.cycles p) (y' : Y.cycles p), F.Joint x.val y'.val ∧ Y.cls p y' = Y.cls p y := by
  have h : F.Joint 0 (Y.diff p y.val) := by
    rw [show Y.diff p y.val=0 from y.property.2]
    exact fun w => (map_zero F.f).symm
  obtain ⟨x,d,hx,hd,j⟩ := s (p:=p) y.property.1 h
  let z : Y.cycles p := ⟨Y.diff (p-1) d,Y.boundary_mem hd⟩
  have k : F.Joint x (y-z).val := j
  have q := F.joint_diff k p
  rw [show Y.diff p (y-z).val=0 from (y-z).property.2] at q
  have dx : X.diff p x = 0 := by
    apply LinearMap.ext
    intro w
    apply i
    rw [← q w,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  refine ⟨⟨x,hx,dx⟩,y-z,k,?_⟩
  refine (map_sub (Y.cls p) y z).trans ?_
  rw [(Y.cls_zero z).mpr ⟨d,hd,rfl⟩,sub_zero]

#print axioms cycle_extend
#print axioms cycle_repair
end BarArrow
end HigherReconstruction.Characteristic
end
