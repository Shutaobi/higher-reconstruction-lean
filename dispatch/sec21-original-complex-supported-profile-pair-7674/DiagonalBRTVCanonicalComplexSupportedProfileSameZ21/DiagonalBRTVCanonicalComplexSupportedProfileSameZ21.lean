import HigherReconstruction.DiagonalBRTVCanonicalComplexOriginalProfileSameZ31
import HigherReconstruction.DiagonalBRTVCanonicalKnorrerSupportedOfOriginalProfile21

/-! Canonical complex supported/OriginalProfile first pair, under the two
existing lists of named hypotheses. Normalized-chart quartet inputs and
original-quotient quartet inputs remain distinct. Preserve the exact
specified supported presentations in the reverse direction. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar
open Characteristic.K.HExt.Unary.Monomial
open PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk
open Axis.MatrixBar.FirstJet BRTV BRTV.SYStalk.OmegaCup31
open ContactDescent.Small.Bridge (PublishedSingleArrowHomotopyInverse31 Uniqueness)
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open DiagonalPowerBoxes
open FormalDiagonalHessian DiagonalMixed BRTV.Hyperbolic
attribute [local irreducible] BRTV.Source.presentation

private theorem canonicalComplexProfilePadLocal21
     {k I : Type} [Field k] [Fintype I] [DecidableEq I]
     (q : _root_.HigherReconstruction.FormalDiagonalHessian.P k I) (hq : q ∈ IsLocalRing.maximalIdeal (_root_.HigherReconstruction.FormalDiagonalHessian.P k I)^2) (n : ℕ) :
     IsLocalRing (rings q n) := by
   have hs : iterate q n ∈ IsLocalRing.maximalIdeal (_root_.HigherReconstruction.FormalDiagonalHessian.P k (BRTV.Hyperbolic.Extra I n))^2 :=
     iterate_sq (F:=q) hq n
   exact Split.quotient_local (iterate q n) hs

variable {I I' R R' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra ℂ R] [_root_.Algebra ℂ R']
  [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R] [IsNoetherianRing R']
local notation "S₀" => actualSYReferenceSingularity31 ℂ (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 ℂ (R:=R')

theorem canonicalSupported_iff_originalProfile_complex_sameWitness21
    (E : Equation ℂ I R) (F : Equation ℂ I' R') (M : Morse ℂ)
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} ℂ,
      LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} ℂ,
      LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} ℂ) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} ℂ)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} ℂ)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} ℂ)
    (pa : Fibre.ConstructedProjectiveQuartetInputs31 (k:=ℂ) (I:=I) (R:=R)
      (F:=(E.split M).normalized.potential) (BRTV.Source.presentation (E.split M) (E.chart M)))
    (pb : Fibre.ConstructedProjectiveQuartetInputs31 (k:=ℂ) (I:=I') (R:=R')
      (F:=(F.split M).normalized.potential) (BRTV.Source.presentation (F.split M) (F.chart M)))
    (cf : Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels (E.split M).normalized.residual))
    (inverse : PublishedSingleArrowHomotopyInverse31.{0,0} ℂ)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : Stage.Shift.DR.Simplicial.Equivalences ℂ (E.split M).normalized.residual)
    (roots : HHPrimitive.Block.RootCondition ℂ)
    (pL : Fibre.ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv E.coords))
    (pR : Fibre.ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv F.coords))
    (orderL : LiteralStandardTakahashiPublished21 ℂ (Fibre.ofEquiv E.coords))
    (orderR : LiteralStandardTakahashiPublished21 ℂ (Fibre.ofEquiv F.coords))
    (padL :
      letI : IsLocalRing (rings E.F (E.padLeft F M)) :=
        canonicalComplexProfilePadLocal21 E.F E.sing (E.padLeft F M)
      Fibre.ConstructedProjectiveQuartetInputs31
        (Fibre.ofEquiv (F := iterate E.F (E.padLeft F M))
          (AlgEquiv.refl : rings E.F (E.padLeft F M) ≃ₐ[ℂ] rings E.F (E.padLeft F M))))
    (padR :
      letI : IsLocalRing (rings E.F (E.padLeft F M)) :=
        canonicalComplexProfilePadLocal21 E.F E.sing (E.padLeft F M)
      ∀ e : rings E.F (E.padLeft F M) ≃ₐ[ℂ] rings F.F (E.padRight F M),
        Fibre.ConstructedProjectiveQuartetInputs31
          (Fibre.ofEquiv (F := iterate F.F (E.padRight F M)) e))
    (period : Periodicity ℂ)
    (P : PerfModel (S₀).model) (Q : PerfModel (T₀).model)
    (P₀ : PerfModel (S₀).supported) (P₁ : PerfModel (T₀).supported) :
    (Nonempty (OnPerfect (S₀).supported (T₀).supported) ↔ E.OriginalProfile F M) ∧
      (E.OriginalProfile F M →
        ∃ q : OnPerfect (S₀).supported (T₀).supported, q.left = P₀ ∧ q.right = P₁) := by
  have backward (h : E.OriginalProfile F M) :
      ∃ q : OnPerfect (S₀).supported (T₀).supported, q.left = P₀ ∧ q.right = P₁ :=
    E.canonicalSupportedPerf_of_originalProfile21
      F M roots h pL pR orderL orderR padL padR period P Q P₀ P₁
  refine ⟨⟨?_, ?_⟩, backward⟩
  · rintro ⟨p⟩
    exact E.originalProfile_canonicalConstructedProjective_complex_fromPublishedSameZ31
      F M Js Jl Ks Kl Ka Kd pa pb p cf inverse cmp cos dr
  · intro h
    obtain ⟨p, _, _⟩ := backward h
    exact ⟨p⟩

#print axioms canonicalSupported_iff_originalProfile_complex_sameWitness21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
