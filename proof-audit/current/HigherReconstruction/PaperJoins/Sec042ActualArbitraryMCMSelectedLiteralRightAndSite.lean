import HigherReconstruction.PaperJoins.Sec085InitialKLiteralNamedRightData
import HigherReconstruction.PaperJoins.Sec042ActualArbitraryMCMPropositionViaNativeDR

/-! Proposition 4.2 on every complete local hypersurface, including
zero-dimensional/nonreduced/reducible ones. Construct the same literal
Booth Σ and canonical finite-module SY models as before, but never
install an Order or require a domain or dimension three. The named
Booth 6.4.6 component law is for the independently constructed literal
Word comparison on the actual free column; its precise MCM hypotheses
are instantiated at the caller's arbitrary dimension d. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory HHPrimitive COS HHBarMap.DGSide Periodic
open Periodic.Cat Periodic.Cat.DG
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
open TableHomLift31 (liftTable_pretriangulated31 liftTableHZeroEquivalence31)
open PrimeGrowth.Hypersurface
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 280000

variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]

variable (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)
variable (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
local notation "Dfull42" => actualKellerOriginalSourceDG85 k R M

/-- Booth's actual nonpositive component theorem on a complete local
Gorenstein hypersurface with an MCM module. The Equation fixes the
ambient complete formal hypersurface. No dimension or domain restriction
is inserted; the MCM dimension is supplied to the named theorem. -/
def ActualLiteralBoothNonpositiveAtAnyDimension42 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Equation k I R →
    ∀ d : ℕ, Dimension R d → Depth.AtLeast R M d →
      ∀ n : ℤ, n ≤ 0 → Function.Bijective (((actualOriginalBoothLiteralWordComparison85 k R M)).onH n)

/-- The standard genuine native per(actual Q) model choices and one
marked Morita trivial cofibration. The literal Q→End(Λe) map is NOT a
free choice in this data. It was constructed from the real i ε_R p
word and is the only map to which the named nonpositive result applies. -/
structure NativeSelectedLiteralKellerRightData42 where
  selectedQuotient : NativeChosenLiteralKellerQuotientModel85 K (Dfull42)
  j : nativeOriginalLiftedSingleton85 (Dfull42) ⟶ nativeOriginalLiftedWorld85 (K.perf (Dfull42))
  cof : F.trivialCof j
  criterion : GenuineNativeMoritaMarkedGeneratorCriterion85 F
  nonpositive : ActualLiteralBoothNonpositiveAtAnyDimension42 k R M

variable {k R M K F}
variable (x : NativeSelectedLiteralKellerRightData42 k R M K F)
variable {I : Type} [Fintype I] [DecidableEq I]
variable (E : Equation k I R) (m : Morse k)
variable (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
variable (cw : CW93PublishedFiniteStatement31 k R)
variable (st : NativeDepthSingletonExtendStacks090R31 (P k I))
variable (pub : PublishedPhysicalDGUniversal85 k)
variable (fib : NativeKellerPhysicalFibrancyRead85 k F)

/-- Construct the genuine selected source's marked regular functor by
Keller's lifting property on the actual native finite-module SY model.
Keep the exact same literal Ξ and all-degree restriction. The generic
native RLP construction requires neither order nor domain. -/
def NativeSelectedLiteralKellerRightData42.extension
    (non : ¬ Module.Free R M) :
    NativeActualBoothPerfectExtensionAtLiteralWord85 k R M
      K.selectInitialSourceRawFlags85 (actualOriginalBoothLiteralWordComparison85 k R M) := by
  letI : IsNoetherianRing R := (BRTV.Fibre.ofEquiv (F:=E.F) E.coords).noetherian
  let e : Stable R M ≃ₐ[k] ((C R M).A k) := Standard.actual k
  have h : (1 : Stable R M) ≠ 0 := fun z => non ((Tak.zero_iff_free R M).mp z)
  letI : Nontrivial ((C R M).A k) := ⟨⟨e 1,e 0,fun z => h (e.injective z)⟩⟩
  let rd : NativeKellerSelectedQuotientRead85 K Dfull42 := x.selectedQuotient.toRead
  let a : ChosenPhysicalKellerRegularSource85 F K Dfull42 :=
    actualSelectedKellerSourceFromOneNativeMoritaInclusion85 F K Dfull42 rd
      x.criterion x.j x.cof
  have H := actualOriginalSYOldAmbientPreKar85 E hDr cw st
  let S := actualOriginalSYChosenFiniteModuleQuotient85 k R
  let q₁ : S.Y.O := nativeRLPExactColumnObject85 k R M S
  have fy : F.MoritaFibrant (nativeOriginalLiftedWorld85 S.Y) :=
    fib _ ⟨q₁⟩ (liftTable_pretriangulated31 H.1)
      (actualOriginalKaroubiAfterEquivalence85
        (liftTableHZeroEquivalence31 S.Y.B.chain.table) H.2)
  -- The original accepted generic RLP bundle is specialized by its
  -- already checked same-column producer; no physical record construction
  -- gets elaborated here. Both helpers have domain-free kernel types.
  let a₀ := actualRegularBoothAtLiteralWordFromNativeRLP85 k R M K F a
    (actualOriginalBoothLiteralWordComparison85 k R M) fy
  let u := a₀.val
  let rd₀ := rd.selectInitialRawFlags85
  have sh := actualChosenSourceHasAllShiftsFromNativePre85
    (K.selectInitialSourceRawFlags85.perf (Dfull42)).B rd₀.sourcePre
  have Ht := actualOriginalSYOldFullThickTargetPreKar85 E hDr cw st (u.f u.Q)
  exact actualNativeLiteralRightExtensionFromRecognizedSelectedSource85 k R M
    K.selectInitialSourceRawFlags85 (actualOriginalBoothLiteralWordComparison85 k R M) u rd₀ hDr pub a₀.property.2 sh Ht.1 Ht.2

/-- The full BoothSite and its original/normalized MF models come from
the actual left half, not from an independently supplied 'site'. -/
def NativeSelectedLiteralKellerRightData42.site (non : ¬ Module.Free R M) :
    BoothSite E M K.selectInitialSourceRawFlags85 m :=
  ActualCanonicalBoothLowerChoices85.toSite E K.selectInitialSourceRawFlags85 m
    ((x.extension E hDr cw st pub fib non).lower E m hDr cw st)

/-- All n≤0 on the caller's actual arbitrary dimension and the exact
same selected site. This is only Booth's named theorem on the literal
Word comparison transported by the previously verified native CW map. -/
theorem NativeSelectedLiteralKellerRightData42.siteNonpositive
    (non : ¬ Module.Free R M) (d : ℕ) :
    (x.site E m hDr cw st pub fib non).Nonpositive d := by
  intro dim depth n hn
  exact (x.extension E hDr cw st pub fib non).inducedNonpositive
    (((actualOriginalBoothLiteralWordComparison85 k R M)).transported_nonpositive (Fibre.ofEquiv (F:=E.F) E.coords) cw
      (x.nonpositive I E d dim depth)) n hn

#print axioms NativeSelectedLiteralKellerRightData42.extension
#print axioms NativeSelectedLiteralKellerRightData42.site
#print axioms NativeSelectedLiteralKellerRightData42.siteNonpositive
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
