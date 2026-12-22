import HigherReconstruction.PeifferNodeGraphBook
import HigherReconstruction.PeifferNodeFlagCount

/-! # Separate the standard formal splitting lemma from the actual target

The external input is the usual right-equivalence splitting of a formal
series of order at least two, in any number of variables. It mentions
neither a threefold nor a contraction algebra nor a residual profile. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar
open MvPowerSeries IsLocalRing
universe u
variable {k I U : Type u} [Field k] [Fintype I] [DecidableEq I]
  [CommRing U] [Algebra k U]

def Morse (k : Type u) [Field k] : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (F : MvPowerSeries I k),
    F ≠ 0 → F ∈ maximalIdeal (MvPowerSeries I k)^2 →
    ∃ (m : ℕ) (A : Split k I (ULift.{u} (Fin m)))
      (e : MvPowerSeries I k ≃ₐ[k] MvPowerSeries I k), e F = A.potential

structure Equation (k I U : Type u) [Field k] [CommRing U] [Algebra k U] where
  F : MvPowerSeries I k
  nz : F ≠ 0
  sing : F ∈ maximalIdeal (MvPowerSeries I k)^2
  coords : U ≃ₐ[k] TargetRing F

namespace Equation
variable (E : Equation k I U) (M : Morse k)
abbrev pairIndex := ULift.{u} (Fin (M I E.F E.nz E.sing).choose)
def split : Split k I (E.pairIndex M) := (M I E.F E.nz E.sing).choose_spec.choose
def move : MvPowerSeries I k ≃ₐ[k] MvPowerSeries I k :=
  (M I E.F E.nz E.sing).choose_spec.choose_spec.choose
theorem moved : E.move M E.F = (E.split M).potential :=
  (M I E.F E.nz E.sing).choose_spec.choose_spec.choose_spec

def chart : U ≃ₐ[k] TargetRing (E.split M).potential :=
  E.coords.trans (Ideal.quotientEquivAlg _ _ (E.move M) (by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun f : MvPowerSeries I k => Ideal.span {f}) (E.moved M).symm))

/-- Literal right equivalence and ideal transport, not just a match of abstract invariants. -/
def IsNode : Prop :=
  ∃ e : Residual.Disk k ≃ₐ[k] MvPowerSeries I k,
    e (Division.relation PowerSeries.X) = E.F ∧
    (Division.equation (PowerSeries.X : PowerSeries (O k))).map e.toRingHom = Ideal.span {E.F}

omit [Fintype I] [DecidableEq I] in
theorem recognized (h : E.IsNode) : Nonempty (Surface k ≃ₐ[k] U) := by
  obtain ⟨e,_,he⟩ := h
  exact ⟨(Ideal.quotientEquivAlg _ _ e he.symm).trans E.coords.symm⟩

#print axioms moved
#print axioms chart
#print axioms recognized
end Equation
end HigherReconstruction.ResidueDual.Node.Chart

