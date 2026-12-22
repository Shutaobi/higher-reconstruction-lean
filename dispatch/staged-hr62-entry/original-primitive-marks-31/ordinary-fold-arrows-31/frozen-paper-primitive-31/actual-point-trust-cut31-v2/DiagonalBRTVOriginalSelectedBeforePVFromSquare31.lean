import HigherReconstruction.DiagonalBRTVOriginalGammaSelectedBeforePV31
import HigherReconstruction.DiagonalBRTVOriginalHZeroInvertibleOfSquare31

/-! Noncircular conditional transport. Models does not contain a
Normalization; both endpoint identifications and the naturality
square refer to its fixed inclusion and old coherent projection. -/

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
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem selectedAlphaSOld_isInvertible_beforePV31
    (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
    (m : Morse k) (sh : Y.G.Shifts) (co : Y.G.Cones) (hR : Y.G.IsZero (Γ R))
    (eC : (p.originalGammaInSing31 J).obj (selectedAlphaCokBeforePV31 E m) ≅
      p.originalSProjection31.obj (selectedAlphaCokBeforePV31 E m))
    (eK : (p.originalGammaInSing31 J).obj (selectedAlphaResBeforePV31 R) ≅
      p.originalSProjection31.obj (selectedAlphaResBeforePV31 R))
    (square : (p.originalGammaInSing31 J).map (selectedAlphaOrdBeforePV31 E m) ≫ eK.hom =
      eC.hom ≫ p.originalSProjection31.map (selectedAlphaOrdBeforePV31 E m)) :
    p.singular.model.dg.Invertible (p.singular.coh.fromMap
      (M:=(selectedAlphaCokBeforePV31 E m).coh) (N:=(selectedAlphaResBeforePV31 R).coh)
      (selectedAlphaOrdBeforePV31 E m)) :=
  Table.originalHZero_invertibleOfSquare31 p.singular.model.dg
    (p.originalGammaInSing31 J) p.originalSProjection31 (selectedAlphaOrdBeforePV31 E m)
    eC eK square (p.selectedAlphaGamma_isIso_beforePV31 J m sh co hR)

#print axioms selectedAlphaSOld_isInvertible_beforePV31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
