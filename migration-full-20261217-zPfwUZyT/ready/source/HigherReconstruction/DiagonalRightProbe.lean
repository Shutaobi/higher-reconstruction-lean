import HigherReconstruction.DiagonalRightAction
import HigherReconstruction.DiagonalProbe

/-!
# The right dg module Hom(−,V) on all framed finite-free probes

The source has arbitrary degree arrows with the graded-commutator
differential. Its composition is actual S-linear composition. Every
target V of matching curvature gives a right dg action, even when V
itself is not free (notably V=(S/I)[a]).
-/

namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower DiagonalWeights DiagonalCurved FormalDiagonalHessian DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M N P : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M] [AddCommGroup N] [Module (Periodic A) N] [Module A N]
    [IsScalarTower A (Periodic A) N] [AddCommGroup P] [Module (Periodic A) P] [Module A P]
    [IsScalarTower A (Periodic A) P]
    (U : Object A (Periodic A) M p) (V : Object A (Periodic A) N p)
    (W : Object A (Periodic A) P p)

def pull (n q t : ℤ) (e : n+q=t) :
    (hom U V).X q →ₗ[A] (hom V W).X n →ₗ[A] (hom U W).X t where
  toFun f := {
    toFun g := ⟨g.val.comp f.val,by
      intro m x hx
      have h := g.property (m+q) _ (f.property m x hx)
      rw [show m+q+n=m+t by omega] at h
      exact h⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_add z.val (f.val x) (g.val x)
  map_smul' a f := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change z.val (a • f.val x) = a • z.val (f.val x)
    rw [← IsScalarTower.algebraMap_smul (Periodic A) a,map_smul,IsScalarTower.algebraMap_smul]

theorem twist_sum {L : Type*} [AddCommGroup L] (n q : ℤ) (x : L) :
    twist (n+q) x = twist n (twist q x) := by
  unfold twist
  split <;> split <;> split <;> first | omega | rfl | rw [neg_neg]

omit [IsScalarTower A (Periodic A) M] in
theorem pull_d (n q : ℤ) (g : (hom V W).X n) (f : (hom U V).X q) :
    (hom U W).d (n+q) (pull U V W n q (n+q) rfl f g) =
      pull U V W (n+1) q (n+q+1) (by omega) f ((hom V W).d n g) +
      twist n (pull U V W n (q+1) (n+q+1) (by omega) ((hom U V).d q f) g) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have ht (m : ℤ) (z : (hom U W).X m) :
      (twist n z).val x = twist n (z.val x) := by unfold twist; split <;> rfl
  rw [hom_apply,Submodule.coe_add,LinearMap.add_apply,ht]
  change W.D (g.val (f.val x)) - twist (n+q) (g.val (f.val (U.D x))) =
    ((hom V W).d n g).val (f.val x) + twist n (g.val (((hom U V).d q f).val x))
  rw [hom_apply,hom_apply,map_sub,twist_map,twist_sum]
  unfold twist
  split <;> split <;> abel

structure Probe (A : Type u) [CommRing A] (p : Periodic A) where
  space : Type u
  [group : AddCommGroup space]
  [overS : Module (Periodic A) space]
  [overA : Module A space]
  [tower : IsScalarTower A (Periodic A) space]
  obj : Object A (Periodic A) space p
  frame : Frame obj

attribute [instance] Probe.group Probe.overS Probe.overA Probe.tower

def source (A : Type u) [CommRing A] (p : Periodic A) : Source.{u,u,u+1} A where
  Obj := Probe A p
  arrows X Y := hom X.obj Y.obj
  unit X := ⟨LinearMap.id,by
    intro m x hx
    rw [add_zero]
    exact hx⟩
  mul {X Y Z} q r g f := pull X.obj Y.obj Z.obj q r (q+r) rfl f g

def rep : ModuleR (source A p) where
  c X := hom X.obj W
  act {X Y} := pull X.obj Y.obj W
  unital _ _ _ := rfl
  assoc _ _ _ _ _ _ := rfl
  leibniz {X Y} n q x f := pull_d X.obj Y.obj W n q x f

#print axioms pull_d
#print axioms source
#print axioms rep
end
end HigherReconstruction.DiagonalRight
