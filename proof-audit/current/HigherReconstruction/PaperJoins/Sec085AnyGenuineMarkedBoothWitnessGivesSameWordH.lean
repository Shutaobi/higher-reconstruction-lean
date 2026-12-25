import HigherReconstruction.PaperJoins.Sec085CompleteGenuineUnderCoefficientHChoice
import HigherReconstruction.PaperJoins.Sec085LiteralWordBoothNonpositiveDirectChosenPsi

/- A real marked Booth comparison in any strict presentation on this exact
native Word chart suffices. The choice of contracting homotopy is genuinely
irrelevant on H in every integer degree. The chart and strict ordinary
coefficient action are fixed, not merely their H⁰ values. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open BRTV.SYStalk.StalkBounded BRTV.BoundedQuotient BRTV.SYStalk.CWArityRows31
open BRTV.SYStalk.OmegaCup31 FormalDiagonalHessian HHPrimitive.COS HHBarMap.DGSide
open FiniteQuotient FiniteQuotient.Standard
set_option autoImplicit false
universe u v
set_option maxRecDepth 11000
set_option maxHeartbeats 1400000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {I : Type} [Fintype I] {F : P k I}
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Xq" => actualSYBoothSourceData85 k R M
local notation "DQ" => full (actualSYBoothSourceData85 k R M)
local notation "Acol" => object (actualSYBoothColumnCoh85 R M)
local notation "Ts" => actualSYTable31 k (R:=R)
local notation "Y" => actualSYBoothColumnEnd85 k R M
local notation "CW" => actualCW73FirstDerivedHomInvariant31 k (R:=R)

/-- Universal linear injectivity in the genuine native total-sum H. Do
not ask elaboration to unfold every original SY model simultaneously. -/
private theorem trueBoothSumMapInjective85
    {k' : Type u} [Field k'] {O : Type v} (T : Table.{u,u,v} k' O)
    (x₀ y₀ : O) (n : ℤ) {x y : T.Hom x₀ y₀ n}
    (h : actualTableRawSumHCohomEquiv31 T x₀ y₀ n x =
      actualTableRawSumHCohomEquiv31 T x₀ y₀ n y) : x=y :=
  (actualTableRawSumHCohomEquiv31 T x₀ y₀ n).injective h

omit [IsLocalRing R] in
private theorem actualSameBoothMarkedTransportedOnH85
    (B C : NativeLiteralWordBoothComparison85 k R M) (n : ℤ) (z : HHPrimitive.COS.H (DQ) n) :
    B.transported.onH n z = C.transported.onH n z := by
  have coeff (a : Module.End R (R × M)) :
      B.transported.alg ((Xq).i a)=C.transported.alg ((Xq).i a) :=
    (B.transported_onCoeff a).trans (C.transported_onCoeff a).symm
  exact nativeBoothHChoice_sameCohomology85 (Xq) (Y) B.transported C.transported coeff n z

omit [Module k M] [IsScalarTower k R M] in
private theorem actualWordReadOnCohomInjectiveAt85
    (s : Fibre k R F) (cw : CW93PublishedFiniteStatement31 k R) (n : ℤ) :
    Function.Injective (actualSYWordOnH31 k (CW) (Acol) (Acol) n) := by
  let c := nativeCW93PublishedChoice_on_fibre31 s cw
  have ff := nativeThetaFullFaithful_of_canonical_CW93_31 k c.reference c.nativeComparison
  exact (actualSYWordOnH_bijective31 k (CW) ff (Acol) (Acol) n).injective

/-- Cut the proof along three already verified arrows: transport into SY,
H-choice there, reflection by the literal CW and total-H comparisons. -/
theorem actualOriginalAnyLiteralBoothCohomologyIndependent85
    (s : Fibre k R F) (cw : CW93PublishedFiniteStatement31 k R)
    (B C : NativeLiteralWordBoothComparison85 k R M) (n : ℤ) (z : HHPrimitive.COS.H (DQ) n) :
    B.onH n z = C.onH n z := by
  have ep := (B.transported_cohomology n z).symm.trans
    ((actualSameBoothMarkedTransportedOnH85 B C n z).trans (C.transported_cohomology n z))
  have ew := trueBoothSumMapInjective85 (Ts) (Acol) (Acol) n ep
  exact actualWordReadOnCohomInjectiveAt85 (M:=M) s cw n ew

/-- The assertion that the *published marked* comparison is a nonpositive
bijection can be supplied independently of any normalization of h. The
two underlying strict maps are not equated. -/
theorem actualOriginalLiteralBoothAnyNamedWitnessSuffices85
    (s : Fibre k R F) (cw : CW93PublishedFiniteStatement31 k R)
    (B : NativeLiteralWordBoothComparison85 k R M)
    (named : ∃ C : NativeLiteralWordBoothComparison85 k R M,
      ∀ n : ℤ, n≤0 → Function.Bijective (C.onH n)) :
    ∀ n : ℤ, n≤0 → Function.Bijective (B.onH n) := by
  obtain ⟨C,h⟩ := named
  intro n hn
  have heq : (B.onH n : HHPrimitive.COS.H (DQ) n → _) = (C.onH n : HHPrimitive.COS.H (DQ) n → _) :=
    funext (actualOriginalAnyLiteralBoothCohomologyIndependent85 s cw B C n)
  change Function.Bijective (B.onH n : HHPrimitive.COS.H (DQ) n → _)
  rw [heq]
  exact h n hn

#print axioms actualOriginalAnyLiteralBoothCohomologyIndependent85
#print axioms actualOriginalLiteralBoothAnyNamedWitnessSuffices85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end