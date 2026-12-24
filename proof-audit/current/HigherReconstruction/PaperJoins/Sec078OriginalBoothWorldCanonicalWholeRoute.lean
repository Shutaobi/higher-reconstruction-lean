import HigherReconstruction.PaperJoins.Sec021OriginalFourFromKellerPerfectAndSameSizeLaw
import HigherReconstruction.PaperJoins.Sec021ActualOneSidedGeometryNoPaddedInputs
import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesFullPathOfZigzag
import HigherReconstruction.MKOrigin

/-! The original Booth world and the canonical singular-Yoneda model
of the SAME ring both compare to the identical literal finite-free
matrix factorization category.  No arbitrary equivalence between
either of the two bases is used to construct that comparison. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic ResidueDual.Node.Chart Periodic

variable {k I R : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  (E : Equation k I R)

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2000000 in
private def actualReferenceOrlovForBooth78
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (st : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    BRTV.Orlov (BRTV.Fibre.ofEquiv (F:=E.F) E.coords)
      (actualSYReferenceSingularity31 k (R:=R)) (BRTV.ordinary E.F) := by
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  letI : IsNoetherianRing R := s.noetherian
  let inputs := constructedProjectiveQuartetInputsOfStacks090R31 s
    (BRTV.affine E.nz) (Fintype.card I - 1)
    (nonzeroEquationCardPred31 E.sing E.nz) hDr
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) cw st
  exact inputs.orlov31 (BRTV.affine E.nz)

variable {E}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2000000 in
/-- Exact original world to actual SY, factoring through the literal
finite-free matrix factorizations of E.F, not just an equivalence
between two unspecified presentations of a singularity category. -/
def originalBoothWorldToActualSYReference78 (p : Models E Y Γ)
    (o : BRTV.Orlov (BRTV.Fibre.ofEquiv (F:=E.F) E.coords)
      (actualSYReferenceSingularity31 k (R:=R)) (BRTV.ordinary E.F)) :
    Route Y.enhancement (actualSYReferenceSingularity31 k (R:=R)).model := by
  have hc : Table.Karoubi.closed (BRTV.free E.F).dg :=
    BRTV.Singularity.FullSource.closed E.sing
  let a := (Route.forward p.inclusion).trans (p.orlov.forward (BRTV.affine E.nz))
  let b := (p.matrix.raw hc).symm.trans ((BRTV.ordinary E.F).raw hc)
  exact (a.trans b).trans (o.forward (BRTV.affine E.nz)).symm

variable {J U : Type} [Fintype J] [DecidableEq J]
  [CommRing U] [Algebra k U] [IsLocalRing U]
  {F : Equation k J U} {Z : Cat.World.{0,1} k}
  {Γ' : ∀ (N : Type) [AddCommGroup N] [Module U N] [Module.Finite U N], Z.O}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
/-- Transport the actual unmarked full Booth route to the two canonical
whole perfect enhancements. No input chooses an image for the residue mark,
nor an extra chart presentation or a support classification of the old worlds. -/
def originalBoothFullPathToCanonicalWhole78
    (p : Models E Y Γ) (q : Models F Z Γ') (route : Cat.Path Y Z)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (cw' : CW93PublishedFiniteStatement31 k U)
    (st : NativeDepthSingletonExtendStacks090R31 (P k I))
    (st' : NativeDepthSingletonExtendStacks090R31 (P k J)) :
    OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
      (actualSYReferenceSingularity31 k (R:=U)).model := by
  let o := actualReferenceOrlovForBooth78 E hDr cw st
  let o' := actualReferenceOrlovForBooth78 F hDr cw' st'
  let a := originalBoothWorldToActualSYReference78 p o
  let b := originalBoothWorldToActualSYReference78 q o'
  let r := (a.symm.trans route.route).trans b
  exact ⟨intrinsicPerf _ (singular_ready E.nz E.sing o),
    intrinsicPerf _ (singular_ready F.nz F.sing o'), r⟩

#print axioms originalBoothWorldToActualSYReference78
#print axioms originalBoothFullPathToCanonicalWhole78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
