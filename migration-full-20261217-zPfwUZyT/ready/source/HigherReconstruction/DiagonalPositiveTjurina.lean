import HigherReconstruction.DiagonalGradedKoszul
import HigherReconstruction.LaurentEvaluateOne
import HigherReconstruction.DiagonalResidueIdeal
import HigherReconstruction.DiagonalExteriorPeak
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Augmentation modulo (F,∂F) descends through the Koszul differential

The single Laurent coefficient is extracted by evaluation u=1 *only
after* projecting to exterior degree zero; for a homogeneous degree-zero
cycle this merely reads its coefficient of u⁰.
-/
namespace HigherReconstruction.DiagonalZero
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalForms KoszulExteriorCone DiagonalExterior
variable (F : P k I)

open LaurentEvaluateOne MvPowerSeries DiagonalResidue

def g : Option I → P k I
  | none => F
  | some i => coordDeriv (R := k) i F

def contact : Ideal (P k I) := Ideal.span (Set.range (g F))

abbrev T := P k I ⧸ contact F

def vacuum (k I : Type*) [Field k] : targetExt k I →+* P k I :=
  (evalOne (P k I)).toRingHom.comp (aug (R := Target k I) (V := TargetVectors k I)).toRingHom

def residue : targetExt k I →+* T F := (Ideal.Quotient.mk (contact F)).comp (vacuum k I)

omit [Fintype I] in
theorem g_weight (i : Option I) :
    diagonalWeight F i = AddMonoidAlgebra.single 1 (g F i) := by cases i <;> rfl

omit [Fintype I] in
theorem g_mem (i : Option I) : g F i ∈ contact F :=
  Ideal.subset_span (Set.mem_range_self _)

theorem weight_zero (v : TargetVectors k I) :
    Ideal.Quotient.mk (contact F) (evalOne _ (row (diagonalWeight F) v)) = 0 := by
  rw [row_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [g_weight,map_mul,evalOne_single,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (g_mem F i),zero_mul]

theorem residue_d (x : targetExt k I) : residue F (koszul F x) = 0 := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a => rw [koszul,CliffordAlgebra.contractLeft_algebraMap,map_zero]
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | ι_mul x v _ =>
    change Ideal.Quotient.mk (contact F) (evalOne _ (aug
      (koszul F (ExteriorAlgebra.ι (Target k I) v * x)))) = 0
    rw [koszul,CliffordAlgebra.contractLeft_ι_mul,map_sub,map_smul,map_mul,aug_ι,zero_mul,
      sub_zero,smul_eq_mul,map_mul,map_mul,weight_zero,zero_mul]

omit [Fintype I] in
theorem g_origin (h : Nonlinear (embedPotential F)) (i : Option I) :
    constantCoeff (g F i) = 0 := by
  have inj : Function.Injective (algebraMap k (Periodic k)) :=
    (algebraMap k (Periodic k)).injective
  apply inj
  rw [map_zero]
  cases i with
  | none =>
    have he := h.zero
    rw [embedPotential,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff] at he
    exact he
  | some j =>
    have he := h.linear j
    rw [embedPotential,coeff_map] at he
    rw [g,← coeff_zero_eq_constantCoeff,coeff_partial,Finsupp.zero_apply,zero_add,
      Nat.cast_one,one_mul,zero_add]
    exact he

omit [Fintype I] in
theorem contact_proper (h : Nonlinear (embedPotential F)) : contact F ≠ ⊤ := by
  have hl : contact F ≤ RingHom.ker constantCoeff := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact g_origin F h i
  intro he
  have hc : constantCoeff (1 : P k I) = 0 :=
    hl (show (1 : P k I) ∈ contact F by rw [he]; exact Submodule.mem_top)
  exact one_ne_zero ((map_one constantCoeff).symm.trans hc)

#print axioms residue_d
#print axioms contact_proper
end
end HigherReconstruction.DiagonalZero
