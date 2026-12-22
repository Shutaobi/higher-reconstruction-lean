import HigherReconstruction.OddRoofDRTaylorDefectCore

/-! Relative-cut reduction of the actual Taylor equation. This isolates the
only missing input as the source-composed *global* sum, with its original
arity cuts and the source parity in exactly the target-side convention. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
open TargetAction DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxSynthPendingDepth 12
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "A" => Mixed.Grade k I W 1
local notation "D" => TargetAction.Degree P W
local notation "J" => SourcePair.SourceFixed k I W
local notation "K" => InvariantCut.fixed (k:=k) D
local notation "F" => TaylorCanonicalCut.F T
local notation "L" => TaylorActualCore.left T
local notation "R" => right T o
local notation "C" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)
local notation "π" => TargetInvariant.parityFixed A

def SourceGlobal : Prop :=
  ∀ (n l r : ℕ) (z : J n),
    InvariantCut.fixedCut D (R n (l+r) z) =
      ∑ a : Fin (n+1),
        (TensorProduct.map (R a.val l) (F (n-a.val) r) (C n a z) +
         TensorProduct.map ((F a.val l).comp (π a.val)) (R (n-a.val) r) (C n a z))

omit [CharZero k] in
private theorem map_sub_first {M N M' N' : Type}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module k M] [Module k N] [Module k M'] [Module k N']
    (a b : M →ₗ[k] M') (c : N →ₗ[k] N') :
    TensorProduct.map (a-b) c = TensorProduct.map a c - TensorProduct.map b c := by
  change TensorProduct.mapBilinear k M N M' N' (a-b) c = _
  rw [map_sub,LinearMap.sub_apply,TensorProduct.mapBilinear_apply,TensorProduct.mapBilinear_apply]

omit [CharZero k] in
private theorem map_sub_second {M N M' N' : Type}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module k M] [Module k N] [Module k M'] [Module k N']
    (a : M →ₗ[k] M') (b c : N →ₗ[k] N') :
    TensorProduct.map a (b-c) = TensorProduct.map a b - TensorProduct.map a c := by
  change TensorProduct.mapBilinear k M N M' N' a (b-c) = _
  rw [map_sub,TensorProduct.mapBilinear_apply,TensorProduct.mapBilinear_apply]

theorem relative_of_source_global (h : SourceGlobal T o) :
    FixedPrimitive.Relative A D C F (defect T o) := by
  intro n m z
  simp only [FixedPrimitive.oneCut,FixedPrimitive.rhs,defect,LinearMap.sub_apply,map_sub,TaylorTargetCut.cut_target,
    map_sub_first,map_sub_second]
  rw [h n 1 (m+1) z, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  abel

theorem undivided_positive (hEq : T.Equation o) (hSwap : Swap T)
    (h : SourceGlobal T o) (m n : ℕ) :
    L n (m+1) = R n (m+1) := by
  exact sub_eq_zero.mp (FixedPrimitive.detected_at_one A D C
    (relative_of_source_global T o h) (defect_core T o hEq hSwap) m n)

#print axioms relative_of_source_global
#print axioms undivided_positive
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
