import HigherReconstruction.DiagonalSelectedTwMarkedSupport
import HigherReconstruction.DiagonalSelectedTwSequential
import HigherReconstruction.MGSelected
import HigherReconstruction.PeifferNodePointResult

/-! Theorem 2.1 and §3.2, directed application on the original rings.
The countable common field is embedded by the sequential construction;
the image of a regular object is not separately chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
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

/-- Only single-object and single-fibre inputs. The mixed transfer
acts on the rows of the actual unmarked dg comparison. There is
no compatibility assertion for an unspecified field embedding. -/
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
  unit : COSmany h
  adj : COSat h
  perf : PerfectAt h
  modules : FreeModels h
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

include src tgt d in
/-- Directed (i) → (ii) on unsplit input equations. The common
countable coefficient field, all transfers and the strictly unital
mixed cells refer to a single transported regular image. -/
theorem original_profile (p : OnPerfect W.supported Z.supported) : E.OriginalProfile F M := by
  let A := E.split M
  let B := F.split M
  obtain ⟨a⟩ := (A.both_charts Z src (E.chart M) (E.split_nz M) _ rfl).1
  obtain ⟨b⟩ := (B.both_charts W tgt (F.chart M) (F.split_nz M) _ rfl).1
  obtain ⟨_,par,c⟩ := A.concrete_to_contact B (E.chart M) (F.chart M)
    a b (E.split_nz M) (F.split_nz M) p d.lh d.left d.right
    (fun u => d.mixed u.rows.some) (Sequential.universal d.roots)
    d.charts d.unit d.adj d.perf d.modules (fun _ => sqrt_neg d.roots)
    d.G d.μ d.scalar d.cf d.ex d.al d.cmp d.cos d.dr d.dr' d.ch d.nul
  exact (E.profile_iff F M).mpr ⟨c,(A.parity_iff B).mpr par⟩

include src tgt d roots in
/-- The reconstruction implication alone needs no presentation of
MCM objects, no Knörrer, no dg transfer in the opposite direction,
no middle singularity model over the base, and no hypothesis of a
domain. Dimension is taken on the intrinsic prime order. -/
theorem reconstruction (p : OnPerfect W.supported Z.supported) :
    E.MinimalContact F M ∧
    (∀ n, Dimension R n → Dimension S n →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) ∧
    (PrimeGrowth.Three R → PrimeGrowth.Three S →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  have small := E.exact_minimal F M roots (original_profile E F M src tgt d p)
  have out (n : ℕ) (x : Dimension R n) (y : Dimension S n) := E.equal_dimension F M x y small
  exact ⟨small,out,fun x y => out 3 (three_chains.mpr x) (three_chains.mpr y)⟩

include src tgt d roots in
/-- All five arrows printed in the proof, including the separate
primitive-corner argument for (iii) → (i). The last implication
uses the *same* witness of the arbitrary full equivalence. -/
theorem directions (base : FreeModels k) (geo : GeometricAt k)
    (kn : Hyperbolic.Periodicity k) (s : Representatives Z) (t : Representatives W) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.StableIsomorphism F
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ → c₂) ∧ (c₂ → c₃) ∧ (c₃ → c₁) ∧ (c₃ → c₄) ∧ (c₄ → c₁) := by
  obtain ⟨a⟩ := src _ E.nz E.sing E.coords
  obtain ⟨b⟩ := tgt _ F.nz F.sing F.coords
  exact ⟨fun p => original_profile E F M src tgt d p.some,
    fun q => ⟨E.padLeft F M,E.padRight F M,(E.exact_minimal F M roots q).2.2.quotient⟩,
    stable_supported E F base geo src tgt,stable_full E F geo kn a b,
    fun p => full_supported a b E.nz E.sing F.nz F.sing s t p.some⟩

include src tgt d roots in
theorem all_equivalent (base : FreeModels k) (geo : GeometricAt k)
    (kn : Hyperbolic.Periodicity k) (s : Representatives Z) (t : Representatives W) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.StableIsomorphism F
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₃ ↔ E.StableContact F) ∧ (c₃ → E.MinimalContact F M) ∧
      (∀ n, Dimension R n → Dimension S n →
        (c₁ ↔ Nonempty (R ≃ₐ[k] S)) ∧ (c₄ ↔ Contact E.F F.F)) := by
  obtain ⟨a,b,c,j,r⟩ := directions E F M src tgt roots d base geo kn s t
  have min := fun z => E.exact_minimal F M roots (a (c z))
  refine ⟨⟨a,fun z => c (b z)⟩,⟨b,fun z => a (c z)⟩,
    ⟨j,fun z => b (a (r z))⟩,⟨r,fun z => j (b (a z))⟩,
    ⟨fun z => ⟨_,_,(min z).2.2⟩,?_⟩,min,?_⟩
  · rintro ⟨m,n,v⟩
    exact ⟨m,n,v.quotient⟩
  · intro n h g
    have fixed := fun z => E.equal_dimension F M h g (min z)
    refine ⟨⟨fun z => (fixed (b (a z))).2.2,?_⟩,⟨fun z => (fixed (b (a (r z)))).2.1,?_⟩⟩
    · rintro ⟨e⟩
      exact c ⟨0,0,⟨(E.coords.symm.trans e).trans F.coords⟩⟩
    · intro y
      exact j ⟨0,0,y.quotient⟩

#print axioms original_profile
#print axioms reconstruction
#print axioms directions
#print axioms all_equivalent
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
end

