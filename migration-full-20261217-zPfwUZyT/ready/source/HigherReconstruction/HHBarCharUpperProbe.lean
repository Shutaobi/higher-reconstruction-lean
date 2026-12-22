import HigherReconstruction.DiagonalDGA
import HigherReconstruction.DiagonalEnrichedBoundaries
/-! §2.5. Literal shifts of the framed probe, and the endomorphism
dg algebra over the coefficient ring before restricting scalars. -/

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

def DiagonalRight.Probe.shift (V : Probe A p) (r : ℤ) : Probe A p where
  space := V.space
  obj := {
    part m := V.obj.part (m+r)
    D := twist r V.obj.D
    homogeneous := by
      intro m x hx
      have h := V.obj.homogeneous (m+r) x hx
      rw [show m+r+1=m+1+r by omega] at h
      unfold twist
      split
      · exact h
      · exact Submodule.neg_mem _ h
    square := by
      intro x
      unfold twist
      split
      · exact V.obj.square x
      · simp only [LinearMap.neg_apply,map_neg,neg_neg,V.obj.square] }
  frame := {
    idx := V.frame.idx
    b := V.frame.b
    w i := r + V.frame.w i
    grade := by
      intro m
      change V.obj.part (m+r) = _
      rw [V.frame.grade]
      apply Submodule.ext
      intro x
      change (∀ j, Mono (m+r+V.frame.w j) (V.frame.b.repr x j)) ↔
        (∀ j, Mono (m+(r+V.frame.w j)) (V.frame.b.repr x j))
      simp only [add_assoc] }

namespace Characteristic.Upper
abbrev H (U V : Probe A p) := hom U.obj V.obj
abbrev Ar (U V : Probe A p) (i : ℤ) := (H U V).X i

def op (e : i+j=n) : Ar V W i →ₗ[A] Ar U V j →ₗ[A] Ar U W n :=
  (pull U.obj V.obj W.obj i j n e).flip

def idP (U : Probe A p) : Ar U U 0 := (source A p).unit U

theorem op_app (e : i+j=n) (x : Ar V W i) (y : Ar U V j) (v : U.space) :
    (op e x y).val v = x.val (y.val v) := rfl

theorem op_d (e : i+j=n) (x : Ar V W i) (y : Ar U V j) :
    (H U W).d n (op e x y) = op (show i+1+j=n+1 by omega) ((H V W).d i x) y +
      twist i (op (show i+(j+1)=n+1 by omega) x ((H U V).d j y)) := by
  subst n
  exact pull_d U.obj V.obj W.obj i j x y

theorem idP_closed (U : Probe A p) : (H U U).d 0 (idP U) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [hom_apply]
  exact sub_self (U.obj.D x)

def endDG (U : Probe A p) : DiagonalDGA.Algebra.{u,u} A where
  c := H U U
  u := idP U
  m := op
  du := idP_closed U
  unit _ := ⟨rfl,rfl⟩
  assoc _ _ _ _ _ := rfl
  leibniz := op_d

#print axioms Probe.shift
#print axioms endDG

end Characteristic.Upper
end HigherReconstruction
