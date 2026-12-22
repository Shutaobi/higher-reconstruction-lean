import HigherReconstruction.PeifferNodeShift

/-! # Ordinary algebraic HH³(k[[s]], M) vanishes when M is left regular
The right action is arbitrary, subject to the bimodule laws. After the
explicit first-slot correction, the cocycle equation forces s-divisibility
of every coefficient to every order. This is an algebraic proof; one
cannot generally replace ordinary cochains by continuous ones.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries FixedPhi
universe u
variable {k M D : Type u} [Field k] [AddCommGroup M] [Module k M]
  [CommRing D] [Module D M]


variable (a : FixedPhi.Actions k D (O k) M) (e : M ≃ₗ[k] O k)
  (left : ∀ x m, e (a.left x m) = x * e m)
  {g : O k → O k → O k → M} (h : a.Cycle g)

def slot (g : O k → O k → O k → M) (x y : O k) : O k := e (g X x y)

include h in
theorem slot_normal : Normal2 k (slot e g) where
  add1 _ _ _ := by rw [slot,h.add2,map_add];rfl
  add2 _ _ _ := by rw [slot,h.add3,map_add];rfl
  smul1 _ _ _ := by rw [slot,h.smul2,map_smul];rfl
  smul2 _ _ _ := by rw [slot,h.smul3,map_smul];rfl
  one1 _ := by rw [slot,h.one2,map_zero]
  one2 _ := by rw [slot,h.one3,map_zero]

def primitive (g : O k → O k → O k → M) (x y : O k) : M :=
  e.symm (solve (slot e g) x y)

include h in
theorem primitive_normal : Normal2 k (primitive e g) := by
  have t := solve_normal _ (slot_normal a e h)
  constructor <;> intros <;> simp only [primitive,t.add1,t.add2,t.smul1,t.smul2,t.one1,t.one2,
    map_add,map_smul,map_zero]

theorem primitive_eval (x y : O k) :
    e (primitive e g x y) = solve (slot e g) x y := e.apply_symm_apply _

include h in
theorem primitive_X (y : O k) : primitive e g X y = 0 := by
  have t := slot_normal a e h
  have b := recurrence (slot e g) 1 y
  rw [mul_one,(solve_normal _ t).one1,t.one1,mul_zero,sub_zero] at b
  rw [primitive,b,map_zero]

include h left in
theorem correct (x y : O k) :
    d2 a.left a.right (primitive e g) X x y = g X x y := by
  rw [d2,primitive_X a e h,primitive_X a e h,add_zero]
  have z : a.right 0 y = 0 := by rw [FixedPhi.Actions.right,map_zero];rfl
  rw [z,sub_zero]
  apply e.injective
  rw [map_sub,left,primitive_eval,primitive_eval,recurrence,sub_sub_cancel]
  rfl

include h left in
theorem detect (zero : ∀ y z, g X y z = 0) (x y z : O k) : g x y z = 0 := by
  have step (t : O k) : g (X*t) y z = a.left X (g t y z) := by
    have q := h.closed X t y z
    have u : a.right 0 z = 0 := by rw [FixedPhi.Actions.right,map_zero];rfl
    simp only [d3,zero,u,add_zero,sub_zero] at q
    exact (sub_eq_zero.mp q).symm
  have step' (t : O k) : e (g t y z) = X * e (g (tail t) y z) := by
    calc
      e (g t y z) = e (g (coeff 0 t • (1:O k) + X * tail t) y z) :=
        congrArg (fun q => e (g q y z)) (expand t)
      _ = _ := by rw [h.add1,h.smul1,h.one1,smul_zero,zero_add,step,left]
  apply e.injective
  rw [map_zero]
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n generalizing x with
  | zero => rw [step',x_zero]
  | succ n ih => rw [step',x_succ,ih]

variable [SMulCommClass D k M]

include h left in
theorem coboundary : d2 a.left a.right (primitive e g) = g := by
  let r := g - d2 a.left a.right (primitive e g)
  have hr : a.Cycle r := a.cycles.sub_mem h (a.boundary_cycle (primitive_normal a e h))
  have hx : ∀ y z, r X y z = 0 := fun y z => sub_eq_zero.mpr (correct a e left h y z).symm
  funext x y z
  exact (sub_eq_zero.mp (detect a e left hr hx x y z)).symm

include left in
theorem vanishing : Subsingleton a.HH3 := by
  have hz (x : a.HH3) : x = 0 := by
    obtain ⟨c,rfl⟩ := a.boundaries.mkQ_surjective x
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨_,primitive_normal a e c.property,coboundary a e left c.property⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

#print axioms coboundary
#print axioms vanishing
end HigherReconstruction.ResidueDual.Node

