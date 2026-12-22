import HigherReconstruction.DiagonalJetCoefficients

/-! # The actual odd exterior linear part and its coefficients -/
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

def linearPart (T : Finset I) (x : End k I) : End k I :=
  ∑ i : T, atom (lin T x i) • gen k i

omit [Fintype I] in
theorem lin_gen (i j : T) : lin T (gen k i) j = if i=j then 1 else 0 := by
  rw [lin,del,gen,Point.partial_single,eval_basis]
  split
  · rw [scalar,map_one,const_one]
  · rw [scalar,map_zero,map_zero]

omit [Fintype I] in
theorem linear_add (u v : End k I) :
    linearPart T (u+v) = linearPart T u + linearPart T v := by
  simp only [linearPart,lin_add,atom_add,add_smul,Finset.sum_add_distrib]

omit [Fintype I] in
theorem linear_scale (r : k) (u : End k I) :
    linearPart T (atom r • u) = atom r • linearPart T u := by
  simp only [linearPart,lin_smul,atom_mul,Finset.smul_sum,smul_smul]

omit [Fintype I] in
theorem linear_gen (i : T) : linearPart T (gen k i) = gen k i := by
  rw [linearPart,Finset.sum_eq_single i]
  · rw [lin_gen,if_pos rfl,atom_one,one_smul]
  · intro j _ h
    rw [lin_gen,if_neg (Ne.symm h),atom_zero,zero_smul]
  · simp

omit [Fintype I] in
theorem linear_zero (h : u ∈ Ef 2) : linearPart T u = 0 := by
  rw [linearPart]
  exact Finset.sum_eq_zero fun i _ => by rw [lin_zero h,atom_zero,zero_smul]

theorem linear_congr (hu : u ∈ central k T) (hw : wt 1 u) : u - linearPart T u ∈ Ef 2 := by
  refine part_induction (fun x => x - linearPart T x ∈ Ef 2) 1 (odd hu hw) hw ?_ ?_ ?_
  · dsimp only
    rw [linear_zero (Submodule.zero_mem (Ef 2)),sub_zero]; exact Submodule.zero_mem _
  · intro x y hx hy
    rw [linear_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  intro w q r hl h
  by_cases hw : w.length = 1
  · have dq : q=0 := by omega
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hw
    rw [hi,dq,part,Point.mono_cons,Point.mono_nil,mul_one]
    change atom r • gen k i - linearPart T (atom r • gen k i) ∈ _
    rw [linear_scale,linear_gen,sub_self]
    exact Submodule.zero_mem _
  have e : part w q r ∈ Ef 2 := Point.decrease em (by omega) (O.part_member w q r)
  rw [linear_zero e,sub_zero]
  exact e

#print axioms lin_gen
#print axioms linear_congr
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
