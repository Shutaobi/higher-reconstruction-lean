import HigherReconstruction.DiagonalJetVacuum

/-!
# Homogeneous Laurent terms: odd part and even residue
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

def atom (r : k) : Periodic k := AddMonoidAlgebra.single 0 r

theorem atom_add (r s : k) : atom (r+s) = atom r + atom s := AddMonoidAlgebra.single_add _ _ _

theorem atom_mul (r s : k) : atom (r*s) = atom r * atom s := by
  rw [atom,atom,atom,AddMonoidAlgebra.single_mul_single,add_zero]

theorem atom_one : atom (1:k) = 1 := rfl

theorem atom_zero : atom (0:k) = 0 := AddMonoidAlgebra.single_zero _

theorem atom_val (r : k) : atom r 0 = r := Finsupp.single_eq_same

omit [Fintype I] [DecidableEq I] in
theorem atom_const (r : k) : const k I (atom r • 1) = r := by
  change vac k I (atom r • 1) 0 = _
  rw [map_smul,vac_one,smul_eq_mul,mul_one,atom_val]

omit [Fintype I] [DecidableEq I] in
theorem const_one : const k I 1 = 1 := by simpa only [atom_one,one_smul] using atom_const (I:=I) (1:k)

theorem parity_bound (hu : u ∈ Ef m) (hw : wt s u) (h : ∀ q : ℤ, 2*q+(m:ℤ) ≠ s) :
    u ∈ Ef (m+1) := by
  refine part_induction (fun x => x ∈ Ef (m+1)) s hu hw (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) ?_
  intro w q r hm e
  have ne : w.length ≠ m := by
    rintro eq
    apply h q
    rwa [← eq]
  exact Point.decrease em (show m+1 ≤ w.length by omega) (O.part_member w q r)

theorem odd (hu : u ∈ central k T) (hw : wt 1 u) : u ∈ Ef 1 :=
  parity_bound (central_mem hu) hw (by intro q; omega)

theorem even (hu : u ∈ central k T) (hw : wt 0 u) :
    u - atom (const k I u) • 1 ∈ Ef 2 := by
  refine part_induction (fun x => x - atom (const k I x) • 1 ∈ Ef 2) 0
    (central_mem hu) hw ?_ ?_ ?_
  · dsimp only
    rw [map_zero,atom_zero,zero_smul,sub_zero]; exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add,atom_add,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  intro w q r _ h
  by_cases hw : w.length = 0
  · have eq : q=0 := by omega
    rw [List.length_eq_zero_iff.mp hw,eq,part,Point.mono_nil]
    change atom r • 1 - atom (const k I (atom r • 1)) • 1 ∈ _
    rw [atom_const,sub_self]; exact Submodule.zero_mem _
  have e : part w q r ∈ Ef 2 := Point.decrease em (by omega) (O.part_member w q r)
  rw [const_zero (Point.decrease em (show 1 ≤ 2 by decide) e),atom_zero,zero_smul,sub_zero]
  exact e

#print axioms atom_const
#print axioms parity_bound
#print axioms odd
#print axioms even
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
