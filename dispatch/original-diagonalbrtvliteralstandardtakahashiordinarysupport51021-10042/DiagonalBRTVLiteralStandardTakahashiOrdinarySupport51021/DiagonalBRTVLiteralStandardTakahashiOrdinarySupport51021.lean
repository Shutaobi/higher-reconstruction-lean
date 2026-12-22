import HigherReconstruction.DiagonalBRTVLiteralCohOrdinaryResolving21
import HigherReconstruction.DiagonalBRTVLiteralCokerFrobeniusHullReflection21
import HigherReconstruction.DiagonalBRTVLiteralStandardConeClosureNonfreeForward21

/-! The actual ordinary finite-module application of Takahashi,
Prop. 1.5, Prop. 5.3, and Thm. 5.10 (also the ordinary part of
Thm. 6.8(1)), gives 5719 on the same original Coker labels.
No stable-geometric category, triangle comparison, or native order
is asked for as a named input. See the applicability ledger for
the precise complete regular original ambient and dimension checks. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The inverse-from-support part of Takahashi 5.10, applied after
Props 1.5 and 5.3. The published application is for the same abstract
hypersurface R with d=dim R; these are not general properties of
an arbitrary local ring. The support on the right is that of the
entire ordinary resolving class, not the support of a chosen label. -/
def ActualCohOrdinarySupportInverseTakahashi51021 (d : ℕ) : Prop :=
  ∀ Pred : Coh R → Prop, ActualCohOrdinaryResolving21 d Pred →
    ∀ W : Coh R, actualCohMCMDepth21 d W →
      _root_.HigherReconstruction.Periodic.Support.nonfree R W.M ⊆ {p | ∃ A : Coh R, Pred A ∧ p ∈ _root_.HigherReconstruction.Periodic.Support.nonfree R A.M} →
      Pred W

variable {k I : Type u} [Field k] [Fintype I] [Algebra k R]
    [IsNoetherianRing R] {F : P k I} (s : Fibre k R F)

omit [IsNoetherianRing R] in
theorem literalStandardTakahashi_of_ordinarySupportInverse51021
    (aAff : Affine F) (d : ℕ) (hc : Fintype.card I = d+1)
    (hBase : Depth.AtLeast R R d)
    (tak : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) d) :
    LiteralStandardTakahashiPublished21 k s := by
  intro U V
  constructor
  · exact literalStandardConeClosure_nonfreeSubset21 (s:=s) aAff
  · intro actualSubset
    apply (literalStandardConeClosure_iff_actualCohFrobeniusForward21 s aAff d hc hBase U V).mpr
    intro Pred hP hU
    let A := s.entryCok U.down
    let B := s.entryCok V.down
    have hu : actualCohMCMDepth21 d A := s.literalEntryCokDepth31 aAff U.down d hBase
    have hv : actualCohMCMDepth21 d B := s.literalEntryCokDepth31 aAff V.down d hBase
    have hAB : _root_.HigherReconstruction.Periodic.Support.nonfree R B.M ⊆ _root_.HigherReconstruction.Periodic.Support.nonfree R A.M := actualSubset
    let P₀ : Coh R → Prop := fun W => actualCohMCMDepth21 d W ∧ Pred W
    have hr : ActualCohOrdinaryResolving21 d P₀ :=
      literalCohFrobeniusForward_toOrdinaryResolving21 s aAff d hc hBase hP hu hU
    have inclusion : _root_.HigherReconstruction.Periodic.Support.nonfree R B.M ⊆ {p | ∃ W : Coh R, P₀ W ∧ p ∈ _root_.HigherReconstruction.Periodic.Support.nonfree R W.M} :=
      fun _ h => ⟨A,⟨hu,hU⟩,hAB h⟩
    exact (tak P₀ hr B hv inclusion).2

#print axioms ActualCohOrdinarySupportInverseTakahashi51021
#print axioms literalStandardTakahashi_of_ordinarySupportInverse51021
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
