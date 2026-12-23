import HigherReconstruction.PaperJoins.Sec021OriginalSupportedProfileCrossFieldOrdinaryKeller
import HigherReconstruction.DiagonalBRTVActualCanonicalKnorrerSupportedPerf21
import HigherReconstruction.DiagonalBRTVActualCanonicalUnmarkedSupportFromArbitraryWhole21
import HigherReconstruction.PeifferNodePointResult
import HigherReconstruction.DiagonalSelectedTwIntrinsic

/-! The printed one-sided condition uses the original ambient dimensions, before choosing any Morse chart. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita BoundedCoh
open SYStalk.OmegaCup31

/-- The same single-presentation data are used on each original fibre and on
both presentations of the one intermediate padded ring. -/
private def namedQuartetForAmbientCycle21
    {k I R : Type} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
    {f : P k I} (s : Fibre k R f) (hf : f ≠ 0)
    (sq : f ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (stk : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    ConstructedProjectiveQuartetInputs31 s := by
  letI : DecidableEq I := Classical.decEq I
  letI : IsNoetherianRing R := s.noetherian
  exact constructedProjectiveQuartetInputsOfStacks090R31 s (affine hf) (Fintype.card I - 1)
    (nonzeroEquationCardPred31 sq hf) hDr (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R)
    cw stk

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
  (CF9CofreeCoordinates31)
open ResidueDual.Node.Chart (Equation Morse fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open Hyperbolic Fibre HHPrimitive

variable {k h l I J R R' : Type} [Field k] [CharZero k]
  [Field h] [CharZero h] [Field l] [CharZero l] [LinearOrder l]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
  {S T : Type} [AddCommGroup S] [Module l S] [AddCommGroup T] [Module l T]

/-- If one side is unchanged, the cotangent-space balance forces both exact
levels. No profile or Morse splitting occurs in this arithmetic. -/
private theorem uniqueOneSidedAmbientCounts21 {v w m n : ℕ}
    (hb : v + 2*m = w + 2*n) (hz : min m n = 0) :
    m = (w-v)/2 ∧ n = (v-w)/2 := by
  rcases le_total m n with h | h
  · have hm : m = 0 := (min_eq_left h).symm.trans hz
    subst m
    constructor <;> omega
  · have hn : n = 0 := (min_eq_right h).symm.trans hz
    subst n
    constructor <;> omega

/-- Theorem 2.1 in the order printed in the manuscript: the two supported
categories, residual contact and quadratic parity, the original two rings
with some one-sided padding (no advance restriction on its indices), and the
two full dg categories. The final equivalence identifies the indices by the
original ambient variable counts independently of each Morse splitting. -/
theorem originalFourConditionsPrintedOneSidedCanonicalSY21
    (E : Equation k I R) (F : Equation k J R') (M : Morse k)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} k)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} k)
    (scalar : l →+* h) (pos : (0:l)<1) (τ : l) (hτ : τ ≠ 0)
    (mass : (b m : ℕ) → Top b m → l)
    (moments : ∀ b m c, NativeMomentSingleDonor31.rows l b m c = 0 →
      NativeMomentSingleDonor31.masses τ (mass b m) c = 0)
    (C : CF9CofreeCoordinates31 l (E.split M).residual S T
      (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (linear9 : C.LiteralCorestriction31 mass) (hCF : C.QD.comp C.U = C.U.comp C.QT)
    (D : ResidueDual.Node.Chart.Core (k':=h) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual)
      (width (E.split M).residual))
    (period : Hyperbolic.Periodicity k)
    (cwPad : letI : IsLocalRing (rings E.F ((Fintype.card J - Fintype.card I) / 2)) :=
        Split.quotient_local _ (iterate_sq E.sing ((Fintype.card J - Fintype.card I) / 2))
      CW93PublishedFiniteStatement31 k (rings E.F ((Fintype.card J - Fintype.card I) / 2)))
    (stPadE : Fibre.NativeDepthSingletonExtendStacks090R31 (P k (Extra I ((Fintype.card J - Fintype.card I) / 2))))
    (stPadF : Fibre.NativeDepthSingletonExtendStacks090R31 (P k (Extra J ((Fintype.card I - Fintype.card J) / 2))))
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)) :
    let c₁ := Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := ∃ m n : ℕ, min m n = 0 ∧ Nonempty (rings E.F m ≃ₐ[k] rings F.F n)
    let c₄ := Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
      (actualSYReferenceSingularity31 k (R:=R')).model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₁ → E.MinimalContact F M) ∧
      (c₁ → ∀ n : ℕ, _root_.HigherReconstruction.PrimeGrowth.Hypersurface.Dimension R n →
        _root_.HigherReconstruction.PrimeGrowth.Hypersurface.Dimension R' n →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) ∧
      (c₃ ↔ Nonempty (rings E.F ((Fintype.card J - Fintype.card I) / 2) ≃ₐ[k] rings F.F ((Fintype.card I - Fintype.card J) / 2))) := by
  intro c₁ c₂ c₃ c₄
  let m₀ : ℕ := (Fintype.card J - Fintype.card I) / 2
  let n₀ : ℕ := (Fintype.card I - Fintype.card J) / 2
  have exactLevels : c₃ ↔ Nonempty (rings E.F m₀ ≃ₐ[k] rings F.F n₀) := by
    constructor
    · rintro ⟨m,n,hz,⟨e⟩⟩
      obtain ⟨hm,hn⟩ := uniqueOneSidedAmbientCounts21 (E.ring_balance F e) hz
      subst m
      subst n
      exact ⟨e⟩
    · intro eqv
      refine ⟨m₀,n₀,?_,eqv⟩
      dsimp only [m₀,n₀]
      rcases le_total (Fintype.card I) (Fintype.card J) with h | h
      · simp [Nat.sub_eq_zero_of_le h]
      · simp [Nat.sub_eq_zero_of_le h]
  let s := Fibre.ofEquiv (F:=E.F) E.coords
  let t := Fibre.ofEquiv (F:=F.F) F.coords
  have a : c₁ → c₂ := by
    rintro ⟨p⟩
    exact originalSupportedPerfToProfileViaAuxiliaryField21 E F M p hNamed hCW hCW' hStacks
      hStacks' Js Jl Ks Kl Ka Kd scalar pos τ hτ mass moments C linear9 hCF D ch nul cos dr dr'
  have minimal : c₂ → E.MinimalContact F M :=
    E.exact_minimal F M (FiniteQuotient.Recognition.rootCondition nul)
  have b : c₂ → c₃ := by
    intro z
    have hm := minimal z
    refine ⟨E.padLeft F M,E.padRight F M,?_,hm.2.2.quotient⟩
    rcases le_total (Fintype.card I) (Fintype.card J) with h | h
    · have hn : E.padRight F M = 0 :=
        Nat.eq_zero_of_not_pos fun hn => (not_lt_of_ge h) (hm.2.1.mp hn)
      simp [hn]
    · have hl : E.padLeft F M = 0 :=
        Nat.eq_zero_of_not_pos fun hl => (not_lt_of_ge h) (hm.1.mp hl)
      simp [hl]
  have c : c₃ → c₄ := by
    rintro ⟨m,n,hz,⟨e⟩⟩
    obtain ⟨hm,hn⟩ := uniqueOneSidedAmbientCounts21 (E.ring_balance F e) hz
    subst m
    subst n
    letI : IsLocalRing (rings E.F m₀) := Split.quotient_local _ (iterate_sq E.sing m₀)
    let s₀ := Fibre.ofEquiv (F:=iterate E.F m₀) (AlgEquiv.refl : rings E.F m₀ ≃ₐ[k] rings E.F m₀)
    let s₁ := Fibre.ofEquiv (F:=iterate F.F n₀) e
    let qE := namedQuartetForAmbientCycle21 s E.nz E.sing hNamed hCW hStacks
    let qF := namedQuartetForAmbientCycle21 t F.nz F.sing hNamed hCW' hStacks'
    let qL := namedQuartetForAmbientCycle21 s₀ (iterate_nz E.nz m₀) (iterate_sq E.sing m₀)
      hNamed cwPad stPadE
    let qR := namedQuartetForAmbientCycle21 s₁ (iterate_nz F.nz n₀) (iterate_sq F.sing n₀)
      hNamed cwPad stPadF
    let P₀ := intrinsicPerf _ (Hyperbolic.singular_ready E.nz E.sing (qE.orlov31 (affine E.nz)))
    let P₁ := intrinsicPerf _ (Hyperbolic.singular_ready F.nz F.sing (qF.orlov31 (affine F.nz)))
    exact ⟨Fibre.actualCanonicalKnorrerWholePerf21 s t (affine E.nz) (affine F.nz)
      qE qF E.nz F.nz E.sing F.sing e qL qR period P₀ P₁⟩
  have d : c₄ → c₁ := by
    rintro ⟨p⟩
    exact Fibre.actualCanonicalUnmarkedSupportFromArbitraryWhole21 t s F.nz E.nz F.sing E.sing
      hNamed hCW' hCW hStacks' hStacks takF takE p
  exact ⟨⟨a,fun z => d (c (b z))⟩,⟨b,fun z => a (d (c z))⟩,
    ⟨c,fun z => b (a (d z))⟩,⟨d,fun z => c (b (a z))⟩,
    fun z => minimal (a z),fun z _ x y =>
      _root_.HigherReconstruction.ResidueDual.Node.Chart.Equation.equal_dimension
        E F M x y (minimal (a z)),exactLevels⟩

#print axioms originalFourConditionsPrintedOneSidedCanonicalSY21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
