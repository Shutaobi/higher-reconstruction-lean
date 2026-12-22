import HigherReconstruction.KCZig

/-! Strict span lifting any specified degree-zero isomorphism in the graded category. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable (B : DG k C) {X Y Z : O} {i j l : ℤ}

variable (e : C.Iso X Y 0)

def lift : B.chain.Cy X Y 0 := Classical.choose (read_surj B e.grade)

theorem lift_read : read B (lift B e) = e.hom := Classical.choose_spec (read_surj B e.grade)

def back : B.chain.Cy Y X 0 :=
  Classical.choose (read_surj B (show e.inv ∈ C.W Y X 0 by simpa only [neg_zero] using e.cog))

theorem back_read : read B (back B e) = e.inv :=
  Classical.choose_spec (read_surj B (show e.inv ∈ C.W Y X 0 by simpa only [neg_zero] using e.cog))

/-- The lift is an actual chain homotopy equivalence. -/
theorem contraction :
    (∃ a ∈ B.chain.raw.W X X (-1),
      B.chain.d X X a = B.chain.raw.mul (lift B e).val (back B e).val - B.chain.raw.one X) ∧
    (∃ b ∈ B.chain.raw.W Y Y (-1),
      B.chain.d Y Y b = B.chain.raw.mul (back B e).val (lift B e).val - B.chain.raw.one Y) := by
  constructor
  · apply (read_eq B (B.chain.mul (lift B e) (back B e)) (B.chain.one X)).mp
    rw [read_mul B (lift B e) (back B e) _ rfl rfl,lift_read,back_read,e.left]
    exact (B.one X).symm
  · apply (read_eq B (B.chain.mul (back B e) (lift B e)) (B.chain.one Y)).mp
    rw [read_mul B (back B e) (lift B e) _ rfl rfl,lift_read,back_read,e.right]
    exact (B.one Y).symm

def across {T : AlgebraDG k} (u : Zigzag T (B.endDG X)) : Zigzag T (B.endDG Y) :=
  cross B (lift B e) e (lift_read B e) u

theorem across_H {T : AlgebraDG k} (u : Zigzag T (B.endDG X))
    (j : ℤ) (a : H T j) :
    e.transport j (B.cohom X X j (u.equiv j a)) =
      B.cohom Y Y j ((across B e u).equiv j a) :=
  cross_H B (lift B e) e (lift_read B e) u j a

def path : Zigzag (B.endDG X) (B.endDG Y) := across B e (.nil _)

theorem path_H (j : ℤ) (a : H (B.endDG X) j) :
    e.transport j (B.cohom X X j a) = B.cohom Y Y j ((path B e).equiv j a) := by
  have h := across_H B e (.nil _) j a
  rw [Zigzag.equiv_nil,LinearEquiv.refl_apply] at h
  exact h

#print axioms contraction
#print axioms across_H
#print axioms path_H

end HigherReconstruction.Periodic.Cat.DG.Interval
