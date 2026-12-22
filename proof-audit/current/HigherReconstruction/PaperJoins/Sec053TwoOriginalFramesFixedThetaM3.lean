import HigherReconstruction.IWWindow
import HigherReconstruction.PaperJoins.Sec053SignedWindowCriterion
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferSameOmega

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
open Fibre.Frame.FrameBridgePC
open PeifferLinear PeifferBridge TwoTerm

attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

universe u
namespace Order.Unmarked
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] {A : Order k R M}
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
    {G : A.Model} (i : A.Unmarked G)
variable {R' N : Type u} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N]
    [IsScalarTower k R' N] [IsAdicComplete (maximalIdeal R') R']
    {B : Order k R' N} [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]
    {J : B.Model} (j : B.Unmarked J)

variable {A₁ A₂ D₁ D₂ : Type u}
    [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring D₁] [Algebra k D₁] [Algebra (O k) D₁] [IsScalarTower k (O k) D₁]
    [Ring D₂] [Algebra k D₂] [Algebra (O k) D₂] [IsScalarTower k (O k) D₂]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2600000 in
include j in
/-- The two actual denominator-marked geometric coefficients, over the same θ. -/
theorem fullOver_iff_originalPeiffer_m3
    (φ₁ : Stable R M ≃ₐ[k] A₁) (Q₁ : Parameter k A₁ D₁)
    (φ₂ : Stable R' N ≃ₐ[k] A₂) (Q₂ : Parameter k A₂ D₂)
    (l₁ : CechSupport.Lift φ₁ Q₁) (l₂ : CechSupport.Lift φ₂ Q₂)
    (ar₁ : G.U.AR φ₁ Q₁) (ar₂ : J.U.AR φ₂ Q₂)
    (sld₁ : l₁.Stacks A.hull) (sld₂ : l₂.Stacks B.hull)
    (s₁ t₁ : (balanced ((C R M).data k)).Choice)
    (s₂ t₂ : (balanced ((C R' N).data k)).Choice)
    (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
    (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)
    (θ : (C R M).A k ≃ₐ[k] (C R' N).A k) :
    let P : Parameter k ((C R M).A k) D₁ :=
      originalWordParameter (K:=k) (R:=R) (M:=M) (B:=A₁) (D:=D₁) φ₁ Q₁
    let Q : Parameter k ((C R' N).A k) D₂ :=
      originalWordParameter (K:=k) (R:=R') (M:=N) (B:=A₂) (D:=D₂) φ₂ Q₂
    let p := originalPeifferCoefficients (K:=k) (R:=R) (M:=M) (B:=A₁) (D:=D₁)
      (H:=A.hull) G.U φ₁ Q₁ l₁ (A.four_three G.U) ar₁ A.res sld₁ s₁
    let q := originalPeifferCoefficients (K:=k) (R:=R') (M:=N) (B:=A₂) (D:=D₂)
      (H:=B.hull) J.U φ₂ Q₂ l₂ (B.four_three J.U) ar₂ B.res sld₂ s₂
    fullOver ((C R M).data k) ((C R' N).data k) θ ↔
      SignedCriterionPC.sameSignedLine (k:=k) (D:=D₁) (E:=D₂) ((C R M).data k)
        ((C R' N).data k) P Q θ s₁ s₂ p q t₁ t₂ := by
  letI := A.active
  letI := B.active
  let P : Parameter k ((C R M).A k) D₁ :=
    originalWordParameter (K:=k) (R:=R) (M:=M) (B:=A₁) (D:=D₁) φ₁ Q₁
  let Q : Parameter k ((C R' N).A k) D₂ :=
    originalWordParameter (K:=k) (R:=R') (M:=N) (B:=A₂) (D:=D₂) φ₂ Q₂
  let p := originalPeifferCoefficients (K:=k) (R:=R) (M:=M) (B:=A₁) (D:=D₁)
    (H:=A.hull) G.U φ₁ Q₁ l₁ (A.four_three G.U) ar₁ A.res sld₁ s₁
  let q := originalPeifferCoefficients (K:=k) (R:=R') (M:=N) (B:=A₂) (D:=D₂)
    (H:=B.hull) J.U φ₂ Q₂ l₂ (B.four_three J.U) ar₂ B.res sld₂ s₂
  exact (i.window j iw roots cos θ).trans
    (SignedCriterionPC.window_iff_sameSignedLine (k:=k) (D:=D₁) (E:=D₂) ((C R M).data k)
      ((C R' N).data k) P Q θ s₁ s₂ p q t₁ t₂)

#print axioms fullOver_iff_originalPeiffer_m3
end Order.Unmarked
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
