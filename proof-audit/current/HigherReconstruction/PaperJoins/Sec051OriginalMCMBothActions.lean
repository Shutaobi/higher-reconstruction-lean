import HigherReconstruction.PaperJoins.Sec051OriginalMCMCanonicalParameterLD
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferSameOmega
import HigherReconstruction.IVReturn
import HigherReconstruction.IQZero
import HigherReconstruction.D5GeoKoszulFrame

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM

open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing PeifferLinear PeifferBridge
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
universe u

section
variable {K Λ : Type u} [Field K] [Ring Λ] [Algebra K Λ]

private def representsOfKernel51 (W : HAdjoin.Data K Λ)
    (P : Pack K W.words.fragment.H0) [Nontrivial W.words.fragment.H0]
    (s : (balanced W).Choice) (b : Coefficients (balanced W) s P.chart.actions) :
    Represents W P where
  e := (BarRead.negative W).symm.trans b.e
  left := by
    intro a x
    obtain ⟨z,rfl⟩ := (BarRead.negative W).surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← BarRead.left W s,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact b.left a z.val z.property
  right := by
    intro x a
    obtain ⟨z,rfl⟩ := (BarRead.negative W).surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← BarRead.right W s,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact b.right a z.val z.property
end

section
variable {S R M : Type u} [CommRing S] [CommRing R] [IsLocalRing R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : Fibre.MF S h.w m n}

/-- Only the modifying depth hypothesis, not a global-dimension bound. -/
theorem originalMCMFourThree51 (U : Fibre.Frame (h:=h) F M)
    (depth : Depth.AtLeast R (Module.End R (R × M)) 3) : U.FourThree := by
  obtain ⟨l,hl,hm,reg,_⟩ := depth
  have all := Depth.Trace.retract (Depth.insert R M) _ (Depth.split_end R M) l reg
  have part := Depth.Trace.retract (LinearMap.inr R R M) (LinearMap.snd R R M) rfl l all
  match l with
  | [r,q,p] => exact U.fourThree_of_regular hm part reg
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
end

variable {K S R M : Type u} [Field K]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K S R]
    [IsScalarTower K S M] [IsScalarTower K R M] [IsAdicComplete (maximalIdeal R) R]
    (h : Hyp S R) (p : Depth.Parameters S 4) (depth : Depth.AtLeast R (Module.End R (R × M)) 3)
    (small : DimensionAtMostOne (singularPrimes R))
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))
    {m n : ℕ} {F : Fibre.MF S h.w m n} (U : Fibre.Frame (h:=h) F M)

/-- Fixed-frame coefficient comparison on the full original dg algebra.
The two external inputs are only on the positive branch of the proof.
In the zero branch `zero_equiv` itself needs neither a frame nor duality. -/
def originalMCMBothActions51
    (ar : Nontrivial ((Standard.C R M).A K) →
      U.AR (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M)
        (Standard.source K (originalMCMFreeLocus51 h p (Depth.generator depth) small) res).chart)
    (ld : Nontrivial ((Standard.C R M).A K) →
      (originalMCMParameterLift51 K h p (Depth.generator depth) small res).Stacks
        (Matlis.Hull.build res)) :
    Represents ((Standard.C R M).data K)
      (_root_.HigherReconstruction.FiniteQuotient.Standard.target K
        (originalMCMFreeLocus51 h p (Depth.generator depth) small) res) := by
  classical
  let W := (Standard.C R M).data K
  let L := originalMCMFreeLocus51 h p (Depth.generator depth) small
  let P := Standard.source K L res
  let T := _root_.HigherReconstruction.FiniteQuotient.Standard.target K L res
  let φ : Stable R M ≃ₐ[K] Stable R M := AlgEquiv.refl
  change Represents W T
  apply Classical.choice
  rcases subsingleton_or_nontrivial ((Standard.C R M).A K) with z | active
  · letI : Subsingleton ((Standard.C R M).A K) := z
    exact ⟨zero_equiv ((Standard.C R M).data K) T⟩
  · letI : Nontrivial ((Standard.C R M).A K) := active
    let l : CechSupport.Lift φ P.chart := originalMCMParameterLift51 K h p (Depth.generator depth) small res
    let B : Pack K ((Standard.C R M).A K) :=
      { R := P.R
        chart := Fibre.Frame.FrameBridgePC.originalWordParameter (K:=K) (R:=R) (M:=M) φ P.chart }
    let s : (balanced ((Standard.C R M).data K)).Choice :=
      Classical.choice (balanced ((Standard.C R M).data K)).choices_exist
    let b : Coefficients (balanced ((Standard.C R M).data K)) s B.chart.actions :=
      Fibre.Frame.FrameBridgePC.originalPeifferCoefficients (H:=Matlis.Hull.build res)
        U φ P.chart l (originalMCMFourThree51 U depth) (ar active) res (ld active) s
    exact ⟨(representsOfKernel51 ((Standard.C R M).data K) B s b).rechart T⟩

#print axioms originalMCMFourThree51
#print axioms originalMCMBothActions51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
