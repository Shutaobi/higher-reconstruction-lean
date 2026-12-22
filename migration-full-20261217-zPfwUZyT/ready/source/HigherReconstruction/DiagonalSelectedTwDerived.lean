import HigherReconstruction.DiagonalSelectedTwOriginalRegular
import HigherReconstruction.DiagonalSelectedTwRightApplication
/-! Actual §3.2 comparison over the original two hypersurface equations
using only the small Slot category and the original marked endomorphism
zigzags, with no free-model, enhanced-Yoneda or target-completion input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (Equation Morse fixedLabels sqrt_neg)
open ResidueDual.Node.Chart.OneWidth
open HHPrimitive.Anchor (Live)
open HHPrimitive.Anchor.Local (chosenBasis)
open HHPrimitive.Anchor.Local.NativeMiddle (LHAt)
open PointRecovery
open scoped Classical
open PrimeGrowth.Hypersurface
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 9900


open ContactDescent.Small.SelectedCells.FiniteTw
open HHPrimitive.Anchor.Local.NativeMiddle (specified)
open DiagonalOrdinary

structure Data (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (Z : Singularity k R) (h l : Type) (K : Type z)
    [Field h] [CharZero h] [Field l] [CharZero l] [Field K] [LinearOrder K] where
  lh : ∀ Y : Live k, LHAt Y (chosenBasis Y)
  left : (E.split M).OperatorAt
  right : (F.split M).OperatorAt
  mixed : ∀ {T : Z.supported.Obj}
      (s : ShiftRows Z.supported Z.marked T), ShiftRows.Native.ObjectLH s
  roots : Block.RootCondition h
  charts : GeometricAt h
  unit : UnitAt h
  adj : COSat h
  G : Hoch.Standard.{0,0} h
  μ : Star.Analytic K l
  scalar : l →+* h
  cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l)
  ex : Kadeishvili.{0,0} h
  al : Crossing.{0,0} h
  cmp : Uniqueness.{0,0} h
  cos : Graph.COS41.{0,0} h
  dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual
  dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual)
    (width (E.split M).residual)
  ch : ChevalleyOpen k
  nul : Moser.InverseLimit.AffineNullstellensatz k

variable (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (src : BRTVon Z) (tgt : BRTVon W) (roots : Block.RootCondition k)
    (d : Data E F M Z h l K)

include d in
/-- Direct application on the original arbitrary equations through
the confined objects. Neither the universal mixed functor nor its
target needs a Yoneda functor on a large category. -/
theorem from_comparisons
    (X : Singularity.Comparison (E.split M) (E.chart M) Z)
    (X' : Singularity.Comparison (F.split M) (F.chart M) W)
    (p : OnPerfect W.supported Z.supported) : E.OriginalProfile F M := by
  let P := E.split M
  let Q := F.split M
  have np := E.split_nz M
  have nq := F.split_nz M
  let A := P.operatorRecord d.left
  let B := Q.operatorRecord d.right
  let mid := specified k d.lh
  obtain ⟨T,a⟩ := X.selected_normalized X' np nq p
  obtain ⟨mix⟩ := ShiftRows.Native.obtains a.rows.some (d.mixed a.rows.some)
  obtain ⟨q,_⟩ := a.with_answers A B
    (ContactDescent.Small.field ∅) (ContactDescent.Small.count Set.countable_empty)
    (Sequential.universal d.roots) mid _ mix.projection mix.shape
  let V := leftOver P Q A B q
  let U := rightOver P Q A B q
  have nv : V.potential ≠ 0 :=
    P.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.U.f
      (first_return P Q A B q) (P.preserves_nonzero np)
  have nu : U.potential ≠ 0 :=
    Q.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.V.f
      (second_return P Q A B q) (Q.preserves_nonzero nq)
  letI : IsLocalRing (Hyp V.potential) := quotient_local _ (full_order V)
  letI : IsLocalRing (Hyp U.potential) := quotient_local _ (full_order U)
  obtain ⟨Z₀,bs⟩ := d.charts _ nv (full_order V)
  obtain ⟨Z₁,bt⟩ := d.charts _ nu (full_order U)
  obtain ⟨L,⟨u⟩⟩ := d.unit q.p.all_rows
  obtain ⟨D,⟨Y⟩,hc,idc⟩ := right_target L
  obtain ⟨_,par,c⟩ := through_mixed P Q A B q Z₀ Z₁ AlgEquiv.refl AlgEquiv.refl bs bt
    (Confine.raiseCat L) D (Confine.mark L) (Confine.push Y) hc idc u
    d.adj (Replacement.each Z₀ D) (Replacement.each Z₁ D)
    np nq (fun _ => sqrt_neg d.roots) d.G d.μ d.scalar d.cf (Q.normalized.ordered h)
    (Kadeishvili.existence d.ex) (Crossing.transport d.al) d.cmp d.cos d.dr d.dr' d.ch d.nul
  exact (E.profile_iff F M).mpr ⟨c,(P.parity_iff Q).mpr par⟩

include src tgt d in
theorem profile (p : OnPerfect W.supported Z.supported) : E.OriginalProfile F M := by
  obtain ⟨X⟩ := ((E.split M).both_charts Z src (E.chart M) (E.split_nz M) _ rfl).1
  obtain ⟨Y⟩ := ((F.split M).both_charts W tgt (F.chart M) (F.split_nz M) _ rfl).1
  exact from_comparisons E F M d X Y p

include src tgt d roots in
theorem reconstruct (p : OnPerfect W.supported Z.supported) :
    E.MinimalContact F M ∧
    (∀ n, Dimension R n → Dimension S n →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) ∧
    (PrimeGrowth.Three R → PrimeGrowth.Three S →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  have m := E.exact_minimal F M roots (profile E F M src tgt d p)
  have out (n : ℕ) (x : Dimension R n) (y : Dimension S n) := E.equal_dimension F M x y m
  exact ⟨m,out,fun x y => out 3 (three_chains.mpr x) (three_chains.mpr y)⟩

#print axioms from_comparisons
#print axioms profile
#print axioms reconstruct
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
end
