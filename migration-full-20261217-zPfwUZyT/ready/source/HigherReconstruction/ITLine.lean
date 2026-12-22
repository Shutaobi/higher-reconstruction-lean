import HigherReconstruction.ITZeroSpan

/-!
# The central cyclic submodule constructed directly from bimodule labels on H⁻¹, with zero interpreted separately
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000

open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)



namespace Represents
variable {W P} (p : Represents W P)

section
variable [Nontrivial W.words.fragment.H0] (s : (balanced W).Choice)

def coefficient : Coefficients (balanced W) s P.chart.actions where
  e := (BarRead.negative W).trans p.e
  left := by
    intro a b hb
    let x : LinearMap.ker (balanced W).bd := ⟨b,hb⟩
    change p.e (BarRead.negative W ((Kernel.actions s).left a x)) =
      P.chart.actions.left a (p.e (BarRead.negative W x))
    rw [BarRead.left W s,p.left]
  right := by
    intro a b hb
    let x : LinearMap.ker (balanced W).bd := ⟨b,hb⟩
    change p.e (BarRead.negative W ((Kernel.actions s).right x a)) =
      P.chart.actions.right (p.e (BarRead.negative W x)) a
    rw [BarRead.right W s,p.right]

def gamma (t : (balanced W).Choice) : P.chart.actions.HH3 :=
  P.chart.actions.kappa ((p.coefficient s).cycle t)

def regularLine (t : (balanced W).Choice) : Set P.chart.actions.HH3 :=
  FixedPhi.cyclic (Subring.center P.R) (p.gamma s t)
end

/-- The independent choice of a unital section never occurs when
the ordinary algebra is zero; in that case it need not even exist. -/
def line : Set P.chart.actions.HH3 := by
  classical
  exact if h : Nontrivial W.words.fragment.H0 then
    let s := Classical.choice (balanced W).choices_exist
    p.regularLine s s
  else {0}

theorem vanishes [Subsingleton W.words.fragment.H0] : p.line = {0} := by
  classical
  have ne : ¬ Nontrivial W.words.fragment.H0 := by
    rintro ⟨x,y,h⟩
    exact h (Subsingleton.elim _ _)
  unfold line
  rw [dif_neg ne]

theorem nonzero_formula [h : Nontrivial W.words.fragment.H0] :
    p.line =
      let s := Classical.choice (balanced W).choices_exist
      p.regularLine s s := by
  classical
  unfold line
  rw [dif_pos h]

#print axioms coefficient
#print axioms gamma
#print axioms line
#print axioms vanishes
#print axioms nonzero_formula
end Represents

end HigherReconstruction.PeifferBar.Adjoined.Modifying

