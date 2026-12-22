import HigherReconstruction.HR67OriginalMarkedCanonicalZeroCycleEndRead
import HigherReconstruction.HR67OriginalMarkedFirstArrowNoHClass
import HigherReconstruction.HR67OriginalRawSingleBackwardNoHClass
import HigherReconstruction.HR67OriginalLiteralSurvivingZeroCycle
import HigherReconstruction.HR67OriginalMarkedTargetLiteralTransport

/-! The class read of the single original marked path, at the
literal deleted target, before one-vertex reindexing. Only the
canonical Raw arrow of the supplied marked H⁰ input is used. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.Jacobi
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a} (P : OriginalSingleCurveHZeroInput a res D)

local notation "X" => (HigherReconstruction.FiniteQuotient.Corner.data (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "Λ" => Module.End R (R × M)

theorem canonicalChosenRaw_markedTarget_zeroClass
    (z : ZeroArray k (PCDual.GZ.gamma P.q)) :
    letI := residueFinite res
    letI := P.fin
    let K := PCDual.GZ.Literal.presentation (none : Option Unit) P.E P.W
      P.normal P.reverse_rule P.time_rule
    Coh.along (marked_target R X K (scalar_bijective k (Standard.C R M))
      (canonicalChosenRaw a res P))
      ((Handoff.label X).symm (q₀ (P.α ((boundariesZero P.E).mkQ z)))) =
        Coh.classOf K.target.dg (originalNativeSurvivingZeroCycle P.E none z) := by
  letI := residueFinite res
  letI := P.fin
  let S₀ := Canonical.start R X
  let T := P.E.differential.pc (none : Option Unit)
  let K := PCDual.GZ.Literal.presentation (none : Option Unit) P.E P.W
    P.normal P.reverse_rule P.time_rule
  let F := canonicalChosenRaw a res P
  let c := Canonical.presentation R X
  let hc := scalar_bijective k (Standard.C R M)
  let first : DG.Arrow (Source.dg X) S₀.adjoin := c.firstArrow hc
  let proj : DG.Arrow T.adjoin K.target.dg := Surviving.projection K.chart.model T.unit
  let p := backwardMarked R X F
  let mid : DG.Zigzag S₀.adjoin T.adjoin := Raw.Zigzag.adjoin (S:=S₀) (U:=T) p
  let u := nativeGZZeroCycle P.E z
  let y : Raw.OriginalEndpointZeroCycle S₀ := (wholeMap F.f).cycles 0 u
  let x₀ : Coh.H (Source.dg X) := (Handoff.label X).symm (q₀ (P.α ((boundariesZero P.E).mkQ z)))
  let x₁ : Coh.H S₀.adjoin := Coh.classOf S₀.adjoin (originalPCNoHCycle S₀ y)
  let x₂ : Coh.H T.adjoin := Coh.classOf T.adjoin (originalPCNoHCycle T u)
  let x₃ : Coh.H K.target.dg := Coh.classOf K.target.dg (originalNativeSurvivingZeroCycle P.E none z)
  have hy : c.E.symm y.val = P.α ((boundariesZero P.E).mkQ z) :=
    canonicalChosenRaw_nativeZeroCycle_end_read a res P z
  have hfirst : Coh.arrow first x₀ = x₁ :=
    (congrArg (fun x : Λ => Coh.arrow first ((Handoff.label X).symm (q₀ x))) hy.symm).trans
      (originalMarkedFirstArrow_noH_class (k:=k) (R:=R) (M:=M) y)
  have hmid : Coh.along mid x₁ = x₂ :=
    Raw.originalSingleBackwardRaw_noH_class (S:=S₀) (T:=T) F u
  have hproj : Coh.arrow proj x₂ = x₃ := originalNativeSurvivingZeroCycle_class P.E none z
  have hshape : mid =
      .fwd (.bwd (.bwd (.nil S₀.adjoin) (Raw.endmap S₀).after) F.change.after)
        (Raw.endmap T).after :=
    Raw.originalSingleBackwardRaw_adjoin_shape (S:=S₀) (T:=T) F
  have hpath : marked_target R X K hc F =
      DG.Zigzag.fwd ((DG.Zigzag.fwd (.nil _) first).concat mid) proj := by
    rw [originalMarkedTarget_literal_transport] <;>
      (unfold Canonical.bridge Coeff.bridge Raw.Zigzag.deleted PC.ChainOf.deleted
       rfl)
  have hseq : Coh.along (marked_target R X K hc F) x₀ =
      Coh.arrow proj (Coh.along mid (Coh.arrow first x₀)) := by
    rw [hpath, hshape]
    simp only [DG.Zigzag.concat, Coh.along, AlgEquiv.trans_apply] <;> rfl
  change Coh.along (marked_target R X K hc F) x₀ = x₃
  calc
    _ = Coh.arrow proj (Coh.along mid (Coh.arrow first x₀)) := hseq
    _ = Coh.arrow proj (Coh.along mid x₁) :=
      congrArg (fun v => Coh.arrow proj (Coh.along mid v)) hfirst
    _ = Coh.arrow proj x₂ := congrArg (Coh.arrow proj) hmid
    _ = _ := hproj

#print axioms canonicalChosenRaw_markedTarget_zeroClass
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
