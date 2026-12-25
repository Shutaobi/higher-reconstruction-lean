import HigherReconstruction.PaperJoins.Sec085BoothCanonicalSYOriginalAndNormalizedFromGamma
import HigherReconstruction.PaperJoins.Sec085SameActualGammaAndCanonicalCokerArrowComposition
import HigherReconstruction.PaperJoins.Sec081D5OriginalHcChosenBoothSameOrlovModels

/- Instantiate the preceding honest route on the actual H_c equation
   and the literal matrix factorization. Natural is now an output;
   the chosen Γ comparison on finite module maps contains neither
   this matrix factorization nor any independent Orlov path. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open HigherReconstruction.PointRecovery HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open BRTV BRTV.Fibre SYStalk.OmegaCup31
open BoundedCoh KoszulBounded31 FormalDiagonalHessian DiagonalMixed
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Fibre.MF.ProbeModel
attribute [local instance] First.four
attribute [local instance] Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 210000
variable {k : Type} [Field k] [CharZero k]
variable (c : k)

/-- Both definitions act on a Fold-cokernel class by the degree-zero
   component of the very same rawEven arrow. -/
theorem originalHcFoldCokerIsProbeEnd85 {p q : ℕ}
    (F : Fibre.MF (Formal.S k) (H_c c) p q) (j : F.ZE k) :
    let s := BRTV.Fibre.ofEquiv (F:=(First.germ c).F) (First.germ c).coords
    letI := Fibre.MF.ProbeModel.modR (GeometryMap.Reduction.equation c) (X F)
    s.foldClosedCokerMap31 (rawEven j) (rawEven_closed j) =
      probeEnd (h:=GeometryMap.Reduction.equation c) j := by
  dsimp only
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (LinearMap.range (Fold.d₁ (X F))).mkQ_surjective v
  rw [BRTV.Fibre.foldClosedCokerMap31_mk]
  change Submodule.Quotient.mk (Fold.closedArPart31 (rawEven j) 0 w) =
    (probeEnd (h:=GeometryMap.Reduction.equation c) j) (Submodule.Quotient.mk w)
  have hs : Fold.closedArPart31 (rawEven j) 0 w = onZero j w := Subtype.ext rfl
  exact (congrArg (fun t : (X F).obj.part 0 => (Submodule.Quotient.mk t : Fold.cok (X F))) hs).trans
    (probeEnd_mk (h:=GeometryMap.Reduction.equation c) (F:=F) j w).symm

/-- On the original physical MF one may instantiate F=b.U.mf.
    No Orlov.Natural premise appears, only the functorial selection of
    the original Γ-stalks in the prescribed SY model. -/
theorem originalHcBoothOrlovNaturalFromFiniteModuleSelection85
    (Y : Cat.World.{0,1} k)
    (Γ : ∀ (N : Type) [AddCommGroup N] [Module (Local.BaseRing c) N]
      [Module.Finite (Local.BaseRing c) N], Y.O)
    (image : ExactImage (Local.BaseRing c) Y.G Γ)
    (inc : Y.enhancement.dg.Embedding
      (actualSYReferenceSingularity31 k (R:=Local.BaseRing c)).model.dg)
    (γsel : ActualGammaStalkNaturalSelection85 Y Γ image inc)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k (Local.BaseRing c))
    (st : NativeDepthSingletonExtendStacks090R31 (Formal.S k))
    {p q : ℕ} (F : Fibre.MF (Formal.S k) (H_c c) p q) :
    (First.originalHcOrlovFromSameModels22 c Y Γ
      (Models.actualBoothCanonicalSYOriginalModels85 (First.germ c) Y Γ inc
        γsel.agree hDr cw st)).Natural image F := by
  let E := First.germ c
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  letI : IsNoetherianRing (Local.BaseRing c) := s.noetherian
  let u := constructedProjectiveQuartetInputsOfStacks090R31 s (BRTV.affine E.nz)
    (Fintype.card Formal.V - 1) (nonzeroEquationCardPred31 E.sing E.nz)
    hDr (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 (Local.BaseRing c)) cw st
  have h := actualCompositeCanonicalOrlovOnClosedMF85 Y Γ image inc γsel s u (BRTV.affine E.nz)
    (X F) (fun j : F.ZE k => rawEven j) (fun j => rawEven_closed j)
  let N := s.cokernel (X F)
  let mFold := fun j : F.ZE k => actualFiniteZeroClass85 Y Γ image (N:=N) (T:=N)
    (s.foldClosedCokerMap31 (rawEven j) (rawEven_closed j))
  let mProbe := fun j : F.ZE k => actualFiniteZeroClass85 Y Γ image (N:=N) (T:=N)
    (probeEnd (h:=GeometryMap.Reduction.equation c) j)
  have labels : mFold = mProbe := by
    funext j
    exact congrArg (fun f : N.M →ₗ[Local.BaseRing c] N.M =>
        actualFiniteZeroClass85 Y Γ image (N:=N) (T:=N) f)
      (originalHcFoldCokerIsProbeEnd85 c F j)
  change Assemble.OnArrows
    ((Route.identityLeg (actualSYReferenceSingularity31 k (R:=Local.BaseRing c)).model).trans
      ((u.orlov31 (BRTV.affine E.nz)).forward (BRTV.affine E.nz)))
    (inc.obj (Γ N.M)) ((BRTV.ordinary E.F).includeFree.obj (X F))
    (Assemble.push inc (Γ N.M) mProbe)
    (Assemble.push (BRTV.ordinary E.F).includeFree (X F)
      (fun j : F.ZE k => Table.degreeZero ⟨rawEven j, rawEven_closed j⟩))
  rw [←labels]
  exact h

#print axioms originalHcFoldCokerIsProbeEnd85
#print axioms originalHcBoothOrlovNaturalFromFiniteModuleSelection85
end HigherReconstruction.D5Contact.Formal.Geometry
end
