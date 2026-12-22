import HigherReconstruction.DiagonalKnorrerTowers
import HigherReconstruction.HHBarCharHExtPolarFinite
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open BRTV.Hyperbolic
namespace Split
universe u v w
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] (A : Split k I J)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 145000

def plusY : Option J → Plus I
  | none => .inr false
  | some j => .inl (A.y j)

def plusW : Option J → Plus I
  | none => .inr true
  | some j => .inl (A.w j)

def plusO : Option (Plus I) := A.o.map Sum.inl

theorem plus_coord : Coordinates A.plusY A.plusW A.plusO where
  left := by
    intro j l e
    cases j <;> cases l <;> simp [plusY] at e ⊢
    exact A.coord.left e
  right := by
    intro j l e
    cases j <;> cases l <;> simp [plusW] at e ⊢
    exact A.coord.right e
  apart := by
    intro j l
    cases j <;> cases l <;> simp [plusY,plusW,A.coord.apart]
  noLeft := by
    intro j
    cases j with
    | none => unfold plusO; cases A.o <;> simp [plusY]
    | some j =>
      have e := A.coord.noLeft j
      unfold plusO
      cases ho : A.o <;> simp [plusY,ho] at e ⊢
      exact e
  noRight := by
    intro j
    cases j with
    | none => unfold plusO; cases A.o <;> simp [plusW]
    | some j =>
      have e := A.coord.noRight j
      unfold plusO
      cases ho : A.o <;> simp [plusW,ho] at e ⊢
      exact e

abbrev extraAxes := axes A.plusY A.plusW A.plusO

theorem inl_axes (i : I) :
    Sum.inl i ∈ A.extraAxes ↔ i ∈ axes A.y A.w A.o := by
  rw [extraAxes,mem_axes,mem_axes]
  unfold plusO
  cases A.o <;> simp [Option.exists,plusY,plusW]

theorem inr_axes (b : Bool) : Sum.inr b ∈ A.extraAxes := by
  rw [extraAxes,mem_axes]
  cases b
  · exact .inl ⟨none,rfl⟩
  · exact .inr (.inl ⟨none,rfl⟩)

def addRest (i : A.residual) : Rest A.extraAxes :=
  ⟨.inl i.val,fun h => i.property ((A.inl_axes i.val).mp h)⟩

def restPlus : A.residual ≃ Rest A.extraAxes :=
  Equiv.ofBijective A.addRest ⟨by
    intro i j e
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)), by
    rintro ⟨i,hi⟩
    cases i with
    | inr b => exact (hi (A.inr_axes b)).elim
    | inl i => exact ⟨⟨i,fun h => hi ((A.inl_axes i).mpr h)⟩,rfl⟩⟩

theorem restPlus_val (i : A.residual) : (A.restPlus i).val = .inl i.val := rfl

#print axioms plus_coord
#print axioms inl_axes
#print axioms inr_axes
#print axioms restPlus

end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end

