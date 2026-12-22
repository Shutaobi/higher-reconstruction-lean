import HigherReconstruction.OGSeparation
import HigherReconstruction.OGAmbient

/-!
# Ambient ring laws for the three carriers used in §6.2 and §6.3
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Ordinary
variable {G : Grading k V} {H : Grading k W}


variable {D : Pointed A}

def coefficient (u : D.UnitAt) : Ambient A.pc where
  direct := coeff_direct A
  negative := fun hi hx => A.pc_nonpos hi hx
  unit := u.one
  one_mem := u.grade
  mul := D.p.bilinear
  left := u.left
  right := u.right
  assoc := D.assoc
  weight := fun hx hy => D.p.mul_grade hx hy
  deriv := by
    intro n x hx y
    have h := D.p.mul_diff x y
    rw [pc_sign hx,D.p.mul_smul_left] at h
    exact h

def words (u : D.UnitAt) : Ambient D.bar where
  direct := words_direct D
  negative := fun hi hx => words_negative D hi hx
  unit := u.lift
  one_mem := u.lift_grade
  mul := D.products.product
  left := u.lift_left
  right := u.lift_right
  assoc := D.prod_assoc
  weight := fun hx hy => D.products.prod_grade hx hy
  deriv := fun hx => D.leibniz hx

open HigherReconstruction.CompletedQuotient
namespace Surviving
variable {I J : Type u} {q : GradedQuiver I J} {e : I}
  (M : Path.Model q e D)

theorem prod_formula (x y : q.Miss e → k) :
    M.select (D.p.mulTest (M.extend x) (M.extend y)) = Path.prod q e x y := by
  change M.select (D.mul _ _) = _
  rw [M.select_mul,M.select_extend,M.select_extend]

def product : (q.Miss e → k) →ₗ[k] (q.Miss e → k) →ₗ[k] (q.Miss e → k) :=
  LinearMap.mk₂ k (Path.prod q e)
    (by
      intro x y z
      rw [← prod_formula M,← prod_formula M x,← prod_formula M y,map_add,D.p.mul_add_left,map_add])
    (by
      intro c x y
      rw [← prod_formula M,← prod_formula M x,map_smul,D.p.mul_smul_left,map_smul])
    (by
      intro x y z
      rw [← prod_formula M,← prod_formula M x y,← prod_formula M x z,map_add,D.p.mul_add_right,map_add])
    (by
      intro c x y
      rw [← prod_formula M,← prod_formula M x y,map_smul,D.p.mul_smul_right,map_smul])

def deleted : Ambient M.deleted where
  direct := direct M
  negative := fun hi hx => negative M hi hx
  unit := M.deletedOne
  one_mem := ⟨M.identity,M.unital.grade,rfl⟩
  mul := product M
  left := M.deleted_left
  right := M.deleted_right
  assoc := M.prod_assoc
  weight := fun hx hy => M.deleted_prod hx hy
  deriv := fun hx => M.leibniz hx

#print axioms deleted
#print axioms words
#print axioms coefficient
end Surviving
end Ordinary
end HigherReconstruction.PCDual
