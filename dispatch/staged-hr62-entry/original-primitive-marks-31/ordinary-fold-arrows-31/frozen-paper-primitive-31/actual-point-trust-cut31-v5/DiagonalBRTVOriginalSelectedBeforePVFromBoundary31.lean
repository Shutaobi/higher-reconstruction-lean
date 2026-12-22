import HigherReconstruction.DiagonalBRTVOriginalSelectedBeforePVFromSquare31
import HigherReconstruction.DiagonalBRTVActualGammaProjectionBoundary31

/-! A cochain certificate for the only still-open original marked
naturality input. Its primitive is explicitly in the old S Hom and
never chosen using the old PV inverse. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem selectedAlphaSOld_isInvertible_fromBoundaryBeforePV31
    (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
    (m : Morse k) (sh : Y.G.Shifts) (co : Y.G.Cones) (hR : Y.G.IsZero (Γ R))
    (eC : (p.originalGammaInSing31 J).obj (selectedAlphaCokBeforePV31 E m) ≅
      p.originalSProjection31.obj (selectedAlphaCokBeforePV31 E m))
    (eK : (p.originalGammaInSing31 J).obj (selectedAlphaResBeforePV31 R) ≅
      p.originalSProjection31.obj (selectedAlphaResBeforePV31 R))
    (b : (p.singular.model.dg.hom
        (p.includeΓ.obj (Γ (selectedAlphaCokBeforePV31 E m).coh.M))
        (p.singular.coh.atModule (selectedAlphaResBeforePV31 R).coh)).X (-1))
    (hb : ((p.singular.model.dg.hom
        (p.includeΓ.obj (Γ (selectedAlphaCokBeforePV31 E m).coh.M))
        (p.singular.coh.atModule (selectedAlphaResBeforePV31 R).coh)).d (-1)) b =
      p.originalGammaProjectionDefect31 J eC eK (selectedAlphaOrdBeforePV31 E m)) :
    p.singular.model.dg.Invertible (p.singular.coh.fromMap
      (M:=(selectedAlphaCokBeforePV31 E m).coh) (N:=(selectedAlphaResBeforePV31 R).coh)
      (selectedAlphaOrdBeforePV31 E m)) :=
  p.selectedAlphaSOld_isInvertible_beforePV31 J m sh co hR eC eK
    ((p.originalGammaProjectionSquare31_iff_boundary J eC eK (selectedAlphaOrdBeforePV31 E m)).mpr ⟨b,hb⟩)

#print axioms selectedAlphaSOld_isInvertible_fromBoundaryBeforePV31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
