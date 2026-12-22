import HigherReconstruction.DiagonalBRTVLiteralCokerFrobeniusForwardSplit21
import HigherReconstruction.DiagonalBRTVLiteralCokerStableRetractRefit21
import HigherReconstruction.DiagonalBRTVLiteralSameTargetKernelStableRetract21
import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerR21
import HigherReconstruction.DiagonalBRTVLiteralEntryCokWeakSameBaseList21
import HigherReconstruction.PeifferDepthRetract

/-! Closure under an actual finite free syzygy of the given ordinary
MCM module. Compare the supplied row to the original signed row ending
in the same module by the literal double suspension, and keep the
resulting 9926 finite-projective factor. This is the internal syzygy
condition for Takahashi Prop. 1.5 and Prop. 5.3, not an assumed closure
or an identification of a native and a geometric triangulation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u

private theorem literalCohWeakOfProjectiveDefect21
    {R : Type u} [CommRing R] [IsLocalRing R] {A C : Coh R}
    (h : literalOriginalCokerStableRetract21 A C) (l : List R)
    (wR : Depth.Weak R l) (wC : Depth.Weak C.M l) :
    Depth.Weak A.M l := by
  obtain ⟨i,p,N,hN,a,b,eq⟩ := h
  letI : Module.Projective R N.M := hN
  letI : Module.Free R N.M :=
    _root_.HigherReconstruction.FiniteQuotient.Recognition.Periodic.free_projective
  let v : A.M →ₗ[R] (C.M × N.M) := i.prod (-a)
  let w : (C.M × N.M) →ₗ[R] A.M := p.coprod b
  have hsplit (x : A.M) : w (v x) = x := by
    have h₀ : p (i x) - x = b (a x) := LinearMap.congr_fun eq x
    calc
      _ = p (i x) - b (a x) := by
        change p (i x) + b (-(a x)) = _
        rw [map_neg, sub_eq_add_neg]
      _ = p (i x) - (p (i x) - x) :=
        congrArg (fun y : A.M => p (i x) - y) h₀.symm
      _ = _ := sub_sub_cancel _ _
  exact Depth.weak_retract l v w hsplit (Depth.weak_product l wC (Depth.free l wR))

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
    [IsLocalRing R] {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include s in
theorem literalCohFrobeniusFreeSyzygyClosed21
    (aAff : Affine F) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hBase : Depth.AtLeast R R d) {Pred : Coh R → Prop}
    (hP : ActualCohFrobeniusForwardClosed21 d Pred)
    {K J B : Coh R} (row : Slice R K.M J.M B.M) (hJ : Module.Free R J.M)
    (hB : actualCohMCMDepth21 d B) (hPB : Pred B) :
    actualCohMCMDepth21 d K ∧ Pred K := by
  obtain ⟨Q,⟨e⟩⟩ := literalOrdinaryCokerCoverOfMCMDepth21 s aAff d hcard B hB
  let Q' := Factor.literalSuspendFactor31 Q.down
  let C := s.entryCok Q'
  let J₀ := s.literalShiftFreeCoh31 Q'
  let S := s.entryCok (Factor.literalSuspendFactor31 Q')
  let b : S.M ≃ₗ[R] B.M := (literalDoubleSuspendCokerR21 s Q.down).trans e
  let original : Slice R C.M J₀.M S.M :=
    ⟨literalShiftInclR31 s Q', literalSignedShiftQuotientR21 s Q',
      literalSignedShiftInclR_injective_of_affine21 s Q' aAff,
      literalSignedShiftQuotientR_surjective21 s Q', literalSignedShiftQuotientR_eqZero21 s Q'⟩
  let supplied : Slice R K.M J.M S.M :=
    ⟨row.i, b.symm.toLinearMap.comp row.p, row.inj, b.symm.surjective.comp row.onto,
      fun z =>
        (show b.symm (row.p z) = 0 ↔ row.p z = 0 from
          ⟨fun h => b.symm.injective (h.trans (map_zero b.symm).symm),
            fun h => (congrArg (fun x : B.M => b.symm x) h).trans (map_zero b.symm)⟩).trans
            (row.exactness z)⟩
  letI : Module.Projective R J₀.M := literalShiftFreeCoh_projective21 s Q'
  letI : Module.Free R J.M := hJ
  letI : Module.Projective R J.M := inferInstance
  have hKC : literalOriginalCokerStableRetract21 K C :=
    literalSameTargetProjectiveSlices_kernelStableRetract21
      (A₀:=K) (J₀:=J) (A₁:=C) (J₁:=J₀) (S:=S) supplied original
  have hC : actualCohMCMDepth21 d C := s.literalEntryCokDepth31 aAff Q' d hBase
  have hQ : actualCohMCMDepth21 d (s.entryCok Q.down) :=
    s.literalEntryCokDepth31 aAff Q.down d hBase
  have hQB : literalOriginalCokerStableRetract21 (s.entryCok Q.down) B := by
    refine ⟨e.toLinearMap,e.symm.toLinearMap,J₀,inferInstance,0,0,?_⟩
    apply LinearMap.ext
    intro x
    change e.symm (e x) - x = (0 : (s.entryCok Q.down).M)
    exact (congrArg (fun y : (s.entryCok Q.down).M => y - x)
      (e.symm_apply_apply x)).trans (sub_self x)
  have hPC : Pred C :=
    literalCokerFrobeniusShiftClosed21 s aAff d hBase hP Q.down (hP.retract hQ hB hQB hPB)
  have hK : actualCohMCMDepth21 d K := by
    obtain ⟨l,hl,hm,hr⟩ := hBase
    have wC : Depth.Weak C.M l := literalEntryCokWeak_onSameBaseList21 s aAff Q' l hr.1
    have wK := literalCohWeakOfProjectiveDefect21 hKC l hr.1 wC
    rcases subsingleton_or_nontrivial K.M with hz | hn
    · exact Or.inl hz
    · letI := hn
      exact Or.inr ⟨l,hl,hm,Depth.regular_of_weak l hm wK⟩
  exact ⟨hK,hP.retract hK hC hKC hPC⟩

#print axioms literalCohWeakOfProjectiveDefect21
#print axioms literalCohFrobeniusFreeSyzygyClosed21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
