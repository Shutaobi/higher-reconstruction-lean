import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiUsingActualLHSelectedTorCOS
import HigherReconstruction.PaperJoins.Sec053LiteralOriginalParameterMarkedHHSquare

/-! Preserve the printed coefficient statement on the actual literal
H-zero algebra and unreduced full dual, not just its ordinary
nativeStableK read. The exact 1253 LH/Tor/COS criterion eliminates
both freely selected fibres and every geometric comparison from this
algebraic iff. The transport square is the previously verified one. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open HigherReconstruction.OriginalFiniteTorPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
variable {R' N : Type} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem originalFixedPhiLiteralFullDualFromLHSelectedTorCOS53
    (phi : (C R M).A k ≃ₐ[k] (C R' N).A k)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iwA : OnLengths R k (Module.End R (R × M)) A.hull.E)
    (iwB : OnLengths R' k (Module.End R' (R' × N)) B.hull.E)
    (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (torA : letI := A.active
      actualTorReadAtFibre53 A (originalPeifferLHFibre51 ((C R M).data k) lh))
    (torB : letI := B.active
      actualTorReadAtFibre53 B (originalPeifferLHFibre51 ((C R' N).data k) lh))
    (cos : letI := A.active
      let F := originalPeifferLHFibre51 ((C R M).data k) lh
      originalCOS35At43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary) :
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, fullH0 ((C R' N).data k) (z.equiv 0 x) =
        phi (fullH0 ((C R M).data k) x)) ↔
    letI := A.active
    letI := B.active
    let FA := originalPeifferLHFibre51 ((C R M).data k) lh
    let FB := originalPeifferLHFibre51 ((C R' N).data k) lh
    let a := actual (T:=R) (M:=M) k
    let b := actual (T:=R') (M:=N) k
    let F := A.pack.chart
    let G := B.pack.chart
    let u := literalOriginalCechHHMark53 F A.supporting 3
    let v := literalOriginalCechHHMark53 G B.supporting 3
    let ma := (F.phiStar (F.reindex a) a 3).trans u
    let mb := (G.phiStar (G.reindex b) b 3).trans v
    let theta := (u.symm.trans ((F.reindex a).phiStar (G.reindex b) phi 3)).trans v
    theta '' (ma '' originalOrdinaryCentralK53 A aAR aLD FA) =
      mb '' originalOrdinaryCentralK53 B bAR bLD FB := by
  letI := A.active
  letI := B.active
  let a := actual (T:=R) (M:=M) k
  let b := actual (T:=R') (M:=N) k
  let s := (a.trans phi).trans b.symm
  let F := A.pack.chart
  let G := B.pack.chart
  let FA := originalPeifferLHFibre51 ((C R M).data k) lh
  let FB := originalPeifferLHFibre51 ((C R' N).data k) lh
  let X := originalOrdinaryCentralK53 A aAR aLD FA
  let Y := originalOrdinaryCentralK53 B bAR bLD FB
  have h₀ : (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, fullH0 ((C R' N).data k) (z.equiv 0 x) = phi (fullH0 ((C R M).data k) x)) ↔
      (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, b.symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        s (a.symm (fullH0 ((C R M).data k) x))) := by
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z, fun x => ?_⟩
      change b.symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        b.symm (phi (a (a.symm (fullH0 ((C R M).data k) x))))
      rw [a.apply_symm_apply, hz x]
    · rintro ⟨z,hz⟩
      refine ⟨z, fun x => b.symm.injective ?_⟩
      have hx := hz x
      change b.symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        b.symm (phi (a (a.symm (fullH0 ((C R M).data k) x)))) at hx
      rw [a.apply_symm_apply] at hx
      exact hx
  have h := originalFixedPhiOnLHSelectedOwnM3FromPublishedInputsTor53 A B s aAR aLD bAR bLD
    iwA iwB roots lh bcl torA torB cos
  exact h₀.trans <| h.trans <|
    (literalMarkedParameterSquare53 F G a b phi 3
      (literalOriginalCechHHMark53 F A.supporting 3)
      (literalOriginalCechHHMark53 G B.supporting 3) X Y).symm

#print axioms originalFixedPhiLiteralFullDualFromLHSelectedTorCOS53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
