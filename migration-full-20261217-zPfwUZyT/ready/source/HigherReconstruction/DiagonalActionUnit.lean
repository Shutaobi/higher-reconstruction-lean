import HigherReconstruction.DiagonalActionEvaluation
import HigherReconstruction.DiagonalAbsoluteRHom

/-! # A closed exact lift of 1 and the actual composition formula on ΦΔ -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalAction
variable {n : ℤ}
abbrev probeH := evaluated (embed_split hb)

abbrev bUnit : cycles ((asL hb).c ()) 0 :=
  ⟨unitB b,ordinary_d_unit b⟩

def sendB (n : ℤ) := onCycles ((augment hb).atObj ()) n

theorem lift_unit :
    ∃ y : cycles ((probeH hb).c ()) 0, sendB hb 0 y = bUnit hb := by
  let π := ((projectL hb).atObj ())
  let τ := ((changeAction hb).back.atObj ())
  have hπ : Cover π := DiagonalScalar.projection_cover (embedPotential F)
    (DiagonalComparison.point (embed_split hb))
  have hτ : ∀ n,Function.Bijective (τ.app n) := (changeAction hb).back_iso ()
  obtain ⟨a,ha⟩ := (hτ 0).2 (bUnit hb).val
  obtain ⟨t,ht⟩ := hπ.onto 0 a
  have hc : ((targetModule hb).c ()).d 0 a = 0 := by
    apply (hτ (0+1)).1
    rw [← τ.comm 0 a,ha,map_zero]
    exact (bUnit hb).property
  obtain ⟨v,hv,hz⟩ := hπ.acyclic 0 (((probeH hb).c ()).d 0 t)
    (((probeH hb).c ()).dd 0 t) (by rw [← π.comm,ht];exact hc)
  refine ⟨⟨t-v,show ((probeH hb).c ()).d 0 (t-v) = 0 by rw [map_sub,hv,sub_self]⟩,?_⟩
  apply Subtype.ext
  change τ.app 0 (π.app 0 (t-v)) = (bUnit hb).val
  rw [map_sub,hz,sub_zero,ht,ha]

def hit (x : cycles (endComplex (embedPotential F)) n)
    (y : cycles ((probeH hb).c ()) 0) : cycles ((probeH hb).c ()) n :=
  onCycles (test (probeH hb) (M := probeH hb) (X := ()) y) n
    (onCycles (strict (embed_split hb)) n x)

theorem hit_actual (x : cycles (endComplex (embedPotential F)) n)
    (y : cycles ((probeH hb).c ()) 0) (f : End (Coeff k I) I) :
    (hit hb x y).val.val f = x.val.val (y.val.val f) := rfl

theorem send_actual (x : cycles (endComplex (embedPotential F)) n)
    (y : cycles ((probeH hb).c ()) 0) (f : End (Coeff k I) I) :
    pairing (sendB hb n (hit hb x y)).val.val f =
      read k I (x.val.val (y.val.val f)) := augment_formula hb n (hit hb x y).val f

#print axioms lift_unit
#print axioms hit_actual
#print axioms send_actual
end
end HigherReconstruction.DiagonalOrdinary
