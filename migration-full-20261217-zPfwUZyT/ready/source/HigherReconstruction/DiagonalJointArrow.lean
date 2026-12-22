import HigherReconstruction.HHBarCharKernel

/-! # Strict arrows on suspended bar complexes

The same map acts on primitive cycles, on coderivations (by the
strict intertwining relation) and on the empty tensor. No equivalence
of Hochschild groups or compatibility on their classes is assumed.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}

open AlgebraBar

structure BarArrow (X : AlgebraBar k g) (Y : AlgebraBar k h) where
  f : Words k A →ₗ[k] Words k B
  unit : f 1 = 1
  chain : ∀ x, Y.b (f x) = f (X.b x)
  prim : ∀ {p : ℤ} {x}, x ∈ AlgebraBar.prim k g p → f x ∈ AlgebraBar.prim k h p

namespace BarArrow
variable (F : BarArrow X Y)

def pointCycle (p : ℤ) : X.pointCycles p →ₗ[k] Y.pointCycles p where
  toFun x := ⟨F.f x.val,F.prim x.property.1,by
    change Y.b (F.f x.val) = 0
    rw [F.chain,show X.b x.val=0 from x.property.2,map_zero]⟩
  map_add' x y := Subtype.ext (map_add F.f x.val y.val)
  map_smul' c x := Subtype.ext (map_smul F.f c x.val)

theorem point_cycle_exact (x : X.pointCycles p) (e : x ∈ X.pointBoundaries p) :
    F.pointCycle p x ∈ Y.pointBoundaries p := by
  obtain ⟨z,hz,h⟩ := e
  change X.b z = x.val at h
  exact ⟨F.f z,F.prim hz,(F.chain z).trans (congrArg F.f h)⟩

def pointMap (p : ℤ) : X.H p →ₗ[k] Y.H p where
  toFun := Quotient.lift (fun x => Y.point p (F.pointCycle p x)) (by
    intro x y e
    apply (Y.point_eq _ _).mpr
    rw [← map_sub]
    exact F.point_cycle_exact _ ((X.point_eq x y).mp (Quotient.sound e)))
  map_add' x y := by
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        change Y.point p (F.pointCycle p (x+y)) = Y.point p (F.pointCycle p x) + Y.point p (F.pointCycle p y)
        rw [map_add,map_add]
  map_smul' c x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      change Y.point p (F.pointCycle p (c • x)) = c • Y.point p (F.pointCycle p x)
      rw [map_smul,map_smul]

def Joint (a : Op k A) (b : Op k B) : Prop :=
  ∀ w, b (F.f w) = F.f (a w)

theorem joint_diff {a : Op k A} {b : Op k B} (e : F.Joint a b) (p : ℤ) :
    F.Joint (X.diff p a) (Y.diff p b) := by
  intro w
  simp only [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    e w,F.chain,e (X.b w),map_sub,map_smul]

theorem joint_bracket {a c : Op k A} {b d : Op k B}
    (e : F.Joint a b) (i : F.Joint c d) (p q : ℤ) :
    F.Joint (comm p q a c) (comm p q b d) := by
  intro w
  simp only [comm,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    e w,i w,e (c w),i (a w),map_sub,map_smul]

theorem joint_point (a : X.cycles p) (b : Y.cycles p) (e : F.Joint a.val b.val) :
    F.pointMap p (X.chi p (X.cls p a)) = Y.chi p (Y.cls p b) := by
  rw [X.chi_mk,Y.chi_mk]
  change Y.point p (F.pointCycle p (X.empty p a)) = _
  have h := e 1
  rw [F.unit] at h
  exact congrArg (Y.point p) (Subtype.ext h.symm)

#print axioms pointMap
#print axioms joint_point
#print axioms joint_bracket
end BarArrow
end HigherReconstruction.Characteristic
end
