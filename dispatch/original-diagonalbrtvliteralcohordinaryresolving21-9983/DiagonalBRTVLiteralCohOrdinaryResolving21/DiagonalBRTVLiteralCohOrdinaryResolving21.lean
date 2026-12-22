import HigherReconstruction.DiagonalBRTVLiteralCohFreeSyzygyClosed21
import HigherReconstruction.DiagonalBRTVLiteralCokerSaturationExtension21

/-! The ordinary finite-module family to which Takahashi Prop. 1.5,
Prop. 5.3, and Thm. 5.10 apply. This records the conditions in
Prop. 1.5, not the conclusion of the cited classification. The full
ordinary MCM condition on the middle of an extension is derived
using the already checked realization of the same supplied row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u

def literalCohTakahashiRing21 (R : Type u) [CommRing R] : Coh R where
  M := R
  group := inferInstance
  mod := inferInstance
  finite := inferInstance

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- These conditions on the full subcategory of finite modules are
the syzygy form of resolving (Takahashi Prop. 1.5) with its objects
lying in CM. In particular direct-summand closure includes repletion
under ordinary isomorphism and is not a native cone hypothesis. -/
structure ActualCohOrdinaryResolving21 (d : ℕ) (Pred : Coh R → Prop) : Prop where
  containsRing : Pred (literalCohTakahashiRing21 R)
  withinCM {A : Coh R} : Pred A → actualCohMCMDepth21 d A
  directSummand {A B : Coh R} (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] A.M) :
    p.comp i = LinearMap.id → Pred B → Pred A
  extensions {A E B : Coh R} (row : Slice R A.M E.M B.M) : Pred A → Pred B → Pred E
  syzygies {A J B : Coh R} (row : Slice R A.M J.M B.M) :
    Module.Free R J.M → Pred B → Pred A

private theorem literalCohMCMDepth_of_split21 (d : ℕ) {A B : Coh R}
    (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] A.M)
    (split : p.comp i = LinearMap.id) (hB : actualCohMCMDepth21 d B) :
    actualCohMCMDepth21 d A := by
  have hsplit (x : A.M) : p (i x) = x := LinearMap.congr_fun split x
  rcases hB with h₀ | hB
  · letI := h₀
    exact Or.inl ⟨fun x y => (hsplit x).symm.trans
      ((congrArg (fun z : B.M => p z) (Subsingleton.elim (i x) (i y))).trans (hsplit y))⟩
  · rcases subsingleton_or_nontrivial A.M with h₀ | hn
    · exact Or.inl h₀
    · letI := hn
      obtain ⟨l,hl,hm,hr⟩ := hB
      exact Or.inr ⟨l,hl,hm,Depth.regular_of_weak l hm
        (Depth.weak_retract l i p hsplit hr.1)⟩

variable {k I : Type u} [Field k] [Fintype I] [Algebra k R]
    {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include s in
private theorem literalCohMCMDepth_of_retainedExtension21
    (aAff : Affine F) (d : ℕ) (hc : Fintype.card I = d+1)
    (hBase : Depth.AtLeast R R d) {A E B : Coh R} (row : Slice R A.M E.M B.M)
    (hA : actualCohMCMDepth21 d A) (hB : actualCohMCMDepth21 d B) :
    actualCohMCMDepth21 d E := by
  obtain ⟨U,⟨eU⟩⟩ := literalOrdinaryCokerCoverOfMCMDepth21 s aAff d hc A hA
  obtain ⟨V,⟨eV⟩⟩ := literalOrdinaryCokerCoverOfMCMDepth21 s aAff d hc B hB
  obtain ⟨f,e,_,_⟩ := literalCokerSliceRealizeRetainedEnds21 s aAff row eU eV
  let Q := (literalStandardConeOfClosed21 (algebraMap k (P k I)) f).down
  have hQ : actualCohMCMDepth21 d (s.entryCok Q) :=
    s.literalEntryCokDepth31 aAff Q d hBase
  exact literalCohMCMDepth_of_split21 d e.symm.toLinearMap e.toLinearMap
    (LinearMap.ext e.apply_symm_apply) hQ

include s in
theorem literalCohFrobeniusForward_toOrdinaryResolving21
    (aAff : Affine F) (d : ℕ) (hc : Fintype.card I = d+1)
    (hBase : Depth.AtLeast R R d) {Pred : Coh R → Prop}
    (hP : ActualCohFrobeniusForwardClosed21 d Pred)
    {A : Coh R} (hA : actualCohMCMDepth21 d A) (hPA : Pred A) :
    ActualCohOrdinaryResolving21 d (fun W => actualCohMCMDepth21 d W ∧ Pred W) := by
  let R₀ := literalCohTakahashiRing21 R
  have hR : actualCohMCMDepth21 d R₀ := Or.inr hBase
  have hPr : Module.Projective R R₀.M := by
    change Module.Projective R R
    infer_instance
  have hR₀A : literalOriginalCokerStableRetract21 R₀ A := by
    refine ⟨0,0,R₀,hPr,LinearMap.id,-LinearMap.id,?_⟩
    exact LinearMap.ext fun x => zero_sub x
  refine ⟨⟨hR,hP.retract hR hA hR₀A hPA⟩,fun hw => hw.1,?_,?_,?_⟩
  · intro L M i p eq hM
    have hL : actualCohMCMDepth21 d L := literalCohMCMDepth_of_split21 d i p eq hM.1
    have r : literalOriginalCokerStableRetract21 L M := by
      refine ⟨i,p,R₀,hPr,0,0,?_⟩
      apply LinearMap.ext
      intro x
      change p (i x) - x = (0 : L.M)
      exact (congrArg (fun z : L.M => z - x) (LinearMap.congr_fun eq x)).trans (sub_self x)
    exact ⟨hL,hP.retract hL hM.1 r hM.2⟩
  · intro L E B row hL hB
    have hE := literalCohMCMDepth_of_retainedExtension21 s aAff d hc hBase row hL.1 hB.1
    exact ⟨hE,hP.extension row.i row.p hL.1 hE hB.1
      ⟨row.inj,row.onto,row.exactness⟩ hL.2 hB.2⟩
  · intro K J B row hFree hB
    exact literalCohFrobeniusFreeSyzygyClosed21 s aAff d hc hBase hP row hFree hB.1 hB.2

#print axioms literalCohTakahashiRing21
#print axioms ActualCohOrdinaryResolving21
#print axioms literalCohMCMDepth_of_split21
#print axioms literalCohMCMDepth_of_retainedExtension21
#print axioms literalCohFrobeniusForward_toOrdinaryResolving21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
