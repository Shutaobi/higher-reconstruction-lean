import HigherReconstruction.DiagonalJetDirection

/-!
# The signed Euler identity in the actual exterior algebra, and in every
successive quotient of the contraction filtration
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T

def eu (k : Type*) [Field k] (T : Finset I) : End k I →ₗ[Periodic k] End k I where
  toFun x := ∑ i : T, gen k i * del k i x
  map_add' x y := by simp only [map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [map_smul,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

omit [Fintype I] in
theorem eu_apply (u : End k I) : eu k T u = ∑ i : T, gen k i * del k i u := rfl

omit [Fintype I] in
theorem eu_one : eu k T 1 = 0 := by
  rw [eu_apply]
  simp only [del,Point.partial_one,mul_zero,Finset.sum_const_zero]

omit [Fintype I] in
theorem eu_step (i j : T) (w : List T) :
    gen k j * del k j (Point.mono em (i::w)) =
      (if i=j then gen k i * Point.mono em w else 0) +
        gen k i * (gen k j * del k j (Point.mono em w)) := by
  rw [del,Point.partial_cons,eval_basis,mul_sub,← mul_assoc,
    eq_neg_of_add_eq_zero_left (contract_anticommutes (em j) (em i)),Point.negmul,
    sub_neg_eq_add,mul_assoc]
  split
  · next h => subst j; rw [one_smul]
  · rw [zero_smul,mul_zero]

omit [Fintype I] in
theorem eu_cons (i : T) (w : List T) :
    eu k T (Point.mono em (i::w)) =
      gen k i * Point.mono em w + gen k i * eu k T (Point.mono em w) := by
  rw [eu_apply,eu_apply,Finset.mul_sum]
  simp only [eu_step,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

omit [Fintype I] in
theorem eu_mono (w : List T) : eu k T (Point.mono em w) = w.length • Point.mono em w := by
  induction w with
  | nil => rw [Point.mono_nil,eu_one,List.length_nil,zero_smul]
  | cons i w ih =>
    rw [eu_cons,ih,Point.mono_cons,List.length_cons,succ_nsmul',mul_smul_comm]

omit [Fintype I] in
theorem eu_mem (h : u ∈ Ef m) : eu k T u ∈ Ef m := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    rw [eu_mono]
    exact (Ef m).toAddSubmonoid.nsmul_mem (Point.mono_mem em w hw) _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

omit [Fintype I] in
theorem euler_mod (h : u ∈ Ef m) : eu k T u - m • u ∈ Ef (m+1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    by_cases e : m=w.length
    · rw [eu_mono,e,sub_self]; exact Submodule.zero_mem _
    have f := Point.mono_mem em w (show m+1 ≤ w.length by omega)
    exact Submodule.sub_mem _ (eu_mem f) ((Ef (m+1)).toAddSubmonoid.nsmul_mem f _)
  | zero => rw [map_zero,smul_zero,sub_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h g =>
    rw [map_add,smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ h g
  | smul c x _ h =>
    have g := Submodule.smul_mem (Ef (m+1)) c h
    rw [smul_sub] at g
    rw [map_smul,smul_comm m]
    exact g

#print axioms eu_mono
#print axioms eu_mem
#print axioms euler_mod
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
