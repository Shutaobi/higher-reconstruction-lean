import HigherReconstruction.DiagonalRightProbe
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Dual Koszul factors in the graded curved probe category

A single dual generator is put on the left in degree +1 and has
differential +a. The second summand in total degree n is V^(n−1).
The module basis comes with both grading and curvature, not merely
a formula for the signed columns into Δ.
-/

namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open FormalDiagonalHessian DiagonalDual DiagonalRight DiagonalCurved DiagonalRect DiagonalWeights
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M]
variable (V : Object A (Periodic A) M p)

def addAxis (a : A) : Object A (Periodic A) (M × M) p where
  part n := (V.part n).prod (V.part (n-1))
  D := extendD V.D (algebraMap A (Periodic A) a)
  homogeneous n x hx := by
    refine ⟨V.homogeneous n _ hx.1,?_⟩
    change algebraMap A (Periodic A) a • x.1 - V.D x.2 ∈ V.part (n+1-1)
    rw [add_sub_cancel_right,IsScalarTower.algebraMap_smul]
    exact (V.part n).sub_mem ((V.part n).smul_mem a hx.1)
      (by simpa only [sub_add_cancel] using V.homogeneous (n-1) _ hx.2)
  square x := by
    apply Prod.ext
    · exact V.square x.1
    · let c := algebraMap A (Periodic A) a
      change c • V.D x.1 - V.D (c • x.1 - V.D x.2) = p • x.2
      rw [map_sub,map_smul,V.square,sub_sub_cancel]

def addFrame (b : Frame V) (a : A) : Frame (addAxis V a) where
  idx := b.idx ⊕ b.idx
  b := b.b.prod b.b
  w := Sum.elim b.w (fun j => b.w j - 1)
  grade n := by
    apply Submodule.ext
    intro x
    change x.1 ∈ V.part n ∧ x.2 ∈ V.part (n-1) ↔ _
    rw [b.grade,b.grade]
    constructor
    · rintro ⟨h,k⟩ (i|j)
      · rw [Module.Basis.prod_repr_inl]
        exact h i
      · rw [Module.Basis.prod_repr_inr]
        change Mono (n+(b.w j - 1)) _
        rw [show n+(b.w j - 1) = n-1+b.w j by omega]
        exact k j
    · intro h
      constructor
      · intro i
        have hi := h (.inl i)
        rw [Module.Basis.prod_repr_inl] at hi
        exact hi
      · intro j
        have hj := h (.inr j)
        rw [Module.Basis.prod_repr_inr] at hj
        rw [show n-1+b.w j = n+(b.w j-1) by omega]
        exact hj

structure Wrapped (A : Type u) [CommRing A] (p : Periodic A)
    (B : Space.{u,u} (Periodic A)) where
  [overA : Module A B.V]
  [tower : IsScalarTower A (Periodic A) B.V]
  obj : Object A (Periodic A) B.V p
  frame : Frame obj



variable {B : Space.{u,u} (Periodic A)}

def Wrapped.bundle (W : Wrapped A p B) : Probe A p where
  space := B.V
  overA := W.overA
  tower := W.tower
  obj := W.obj
  frame := W.frame

def Wrapped.step (W : Wrapped A p B) (a : A) : Wrapped A p (double B) := by
  letI := W.overA
  letI := W.tower
  exact {
    overA := inferInstanceAs (Module A (B.V × B.V))
    tower := inferInstanceAs (IsScalarTower A (Periodic A) (B.V × B.V))
    obj := addAxis W.obj a
    frame := addFrame W.obj W.frame a }

def Wrapped.d (W : Wrapped A p B) : Module.End (Periodic A) B.V := by
  letI := W.overA
  exact W.obj.D

variable {J : Type v} (U : Probe A p) (x : J → A)

def stage : ∀ s : List J, Wrapped A p (DiagonalDual.source (Periodic A) U.space s)
  | [] => { overA := U.overA, tower := U.tower, obj := U.obj, frame := U.frame }
  | j :: s => (stage s).step (x j)

theorem stage_D (s : List J) :
    (stage U x s).d = dualD U.obj.D (fun j => algebraMap A (Periodic A) (x j)) s := by
  induction s with
  | nil => rfl
  | cons j s ih => exact congrArg (fun d => extendD d (algebraMap A (Periodic A) (x j))) ih

#print axioms addAxis
#print axioms addFrame
#print axioms stage_D
end
end HigherReconstruction.DiagonalDualProbe
