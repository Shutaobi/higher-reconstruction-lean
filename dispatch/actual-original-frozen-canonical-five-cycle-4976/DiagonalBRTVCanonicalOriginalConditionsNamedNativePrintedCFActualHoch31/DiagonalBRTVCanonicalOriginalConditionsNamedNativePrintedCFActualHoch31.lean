import HigherReconstruction.DiagonalBRTVOriginalProfileNamedNativePrintedCFActualHoch31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaOriginalSupportFromWhole31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaOriginalWholeFromStable31

/-! The entire original printed five-cycle on precisely the two
canonical literal Σ dg models, with their genuine same-model support
and named exterior inputs. The initial source comparisons come from
the two exact Coker functors, not from a uniform BRTVon on either
original endpoint. The actual transported h charts, common middle
stable chart, measure/CF, Lowen/Keller and marked support are retained.
No new underlying dg comparison is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels Equation Morse)
open ResidueDual.Node.Chart.OneWidth
open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open CategoryTheory BRTV.Source.Raw BRTV.SYStalk.OmegaCup31 BRTV.BoundedCoh BRTV.BoundedQuotient
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
variable (hCE : CW93PublishedFiniteStatement31 k R) (hCF : CW93PublishedFiniteStatement31 k R')
    (hOE : SecondDerivedPresentedStalkCover31 k (BRTV.Source.presentation (E.split M) (E.chart M)))
    (hOF : SecondDerivedPresentedStalkCover31 k (BRTV.Source.presentation (F.split M) (F.chart M)))
    (hME : SecondDerivedEntryCokStableMapsOneWay31 k (BRTV.Source.presentation (E.split M) (E.chart M)))
    (hMF : SecondDerivedEntryCokStableMapsOneWay31 k (BRTV.Source.presentation (F.split M) (F.chart M)))

local notation "hΣ₀" =>
  canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 (E.chart M) (E.split_nz M) hCE hOE hME
local notation "hΣ₁" =>
  canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 (F.chart M) (F.split_nz M) hCF hOF hMF
local notation "S₀" => canonicalSigmaPrintedLiteralSingularity31 (E.chart M) (E.split_nz M) hΣ₀
local notation "S₁" => canonicalSigmaPrintedLiteralSingularity31 (F.chart M) (F.split_nz M) hΣ₁

theorem canonical_original_conditions_from_named_native_printed_CF_actual_Hoch31
    (s : SupportModel S₀) (t : SupportModel S₁)
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} h, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} h, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} h) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} h)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} h) (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (printed : Unsuspend.Seven (Grid.CFSource.B (fixedLabels (E.split M).residual) l)
      (Cross.Matrix.matrixComponent μ (fixedLabels (E.split M).residual)
        ((E.split M).normalized.ordered l) (fun _ _ => frame)))
    (ex : Kadeishvili.{0,0} h) (inv : PublishedSingleArrowHomotopyInverse31.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual) (width (E.split M).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    let c₁ := Nonempty (OnPerfect (S₁).supported (S₀).supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.StableContact F
    let c₄ := E.StableIsomorphism F
    let c₅ := Nonempty (OnPerfect (S₁).model (S₀).model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₅) ∧ (c₅ ↔ c₁) ∧
      (c₄ → E.MinimalContact F M) ∧
      (∀ m n, Contact (Hyperbolic.iterate E.F m) (Hyperbolic.iterate F.F n) →
        m = E.padLeft F M + min m n ∧ n = E.padRight F M + min m n) ∧
      (c₁ → Fintype.card I = Fintype.card I' → Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) ∧
      (c₁ → ∀ [IsDomain R] [IsDomain R'], PrimeGrowth.Three R → PrimeGrowth.Three R' →
        Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) := by
  have f : Nonempty (OnPerfect (S₁).supported (S₀).supported) → E.OriginalProfile F M :=
    original_profile_from_named_native_and_printed_CF_actual_Hoch31 E F M hCE hCF hOE hOF hME hMF
      roots lh up mixed emb charts unit adj perf modules Js Jl Ks Kl Ka Kd μ scalar printed
      ex inv cmp cos dr dr' ch nul
  have g : E.OriginalProfile F M → E.StableContact F := fun p =>
    ⟨E.padLeft F M,E.padRight F M,(E.exact_minimal F M roots p).2.2⟩
  have j : E.StableContact F → E.StableIsomorphism F := by
    rintro ⟨m,n,u⟩
    exact ⟨m,n,u.quotient⟩
  have r : E.StableIsomorphism F → Nonempty (OnPerfect (S₁).model (S₀).model) :=
    canonicalSigma_original_whole_from_stable31 E F M hΣ₀ hΣ₁ roots geoBase kn
  have w : Nonempty (OnPerfect (S₁).model (S₀).model) →
      Nonempty (OnPerfect (S₁).supported (S₀).supported) := by
    rintro ⟨P⟩
    exact canonicalSigma_original_support_from_whole31 E F M hΣ₀ hΣ₁ s t P
  have fromRing : E.StableIsomorphism F → E.OriginalProfile F M :=
    fun x => f (w (r x))
  refine ⟨⟨f,fun x => w (r (j (g x)))⟩,⟨g,fun x => fromRing (j x)⟩,
    ⟨j,fun x => g (fromRing x)⟩,⟨r,fun x => j (g (f (w x)))⟩,
    ⟨w,fun x => r (j (g (f x)))⟩,
    fun x => E.exact_minimal F M roots (fromRing x),?_,?_,?_⟩
  · intro m n c
    exact E.cancellation_counts F M (fromRing (j ⟨m,n,c⟩)) c
  · intro z h₀
    have h := (E.split M).fixed_ambient (F.split M) roots ((E.profile_iff F M).mp (f z)) h₀
    have q := (E.split_contact M).trans (h.trans (F.split_contact M).symm)
    obtain ⟨u⟩ := q.quotient
    exact ⟨q,⟨(E.coords.trans u).trans F.coords.symm⟩⟩
  · intro z _ _ d d'
    exact E.fixed_three F M d d' roots (f z)

#print axioms canonical_original_conditions_from_named_native_printed_CF_actual_Hoch31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
