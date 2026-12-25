import HigherReconstruction.PaperJoins.Sec085BoothCanonicalSYOriginalAndNormalizedFromGamma
import HigherReconstruction.DiagonalBRTVAdmitMatrix
import HigherReconstruction.DiagonalBRTVAdmitRoute
import HigherReconstruction.DiagonalBRTVTransferClosed
import HigherReconstruction.DiagonalBRTVClosed

/-! Morita fibrancy prerequisites for the actual finite SY target, using
the original E and its already constructed Orlov quartet. There is no
hypothesis of isolatedness, no separately supplied target split idempotent
or cone, no KY axiom, and no arbitrary route between two categories. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery PointRecovery.Morita CategoryTheory ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalRight BoundedCoh KoszulBounded31 SYStalk.OmegaCup31
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 2200000
variable {k I R : Type} [Field k] [Fintype I] [DecidableEq I]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  (E : Equation k I R)
  (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
  (cw : CW93PublishedFiniteStatement31 k R)
  (st : NativeDepthSingletonExtendStacks090R31 (P k I))
local notation "Sref" => actualSYReferenceSingularity31 k (R:=R)

include E hDr cw st in
/-- Route.pre/Karoubi apply to genuine dg routes, not just an ordinary
H⁰ equivalence. The projective matrix target retracts to the genuine
free matrix category because its formal-local homotopy idempotents
split. Its shifts and cones have actual upper-triangular formulas. -/
theorem actualSYOriginalPreAndKaroubiFromConstructedOrlov85 :
    (Sref).model.dg.Pretriangulated ∧ Table.Karoubi.closed (Sref).model.dg := by
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  letI : IsNoetherianRing R := s.noetherian
  let a := BRTV.affine E.nz
  let u := constructedProjectiveQuartetInputsOfStacks090R31 s
    a (Fintype.card I - 1) (nonzeroEquationCardPred31 E.sing E.nz) hDr
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) cw st
  have hc : Table.Karoubi.closed (BRTV.free E.F).dg :=
    Projector.closed (algebraMap k (P k I)) ((BRTV.Fibre.max_iff _).mp
      (Ideal.pow_le_self (by decide : 2 ≠ 0) E.sing))
  have hp : (BRTV.free E.F).dg.Pretriangulated :=
    Slice.pre (PointRecovery.curvature E.F) (algebraMap k (P k I))
  let r : Route (Sref).model (BRTV.free E.F) :=
    ((u.orlov31 a).forward a).trans ((BRTV.ordinary E.F).raw hc).symm
  exact ⟨r.pre.mpr hp,r.karoubi.mpr hc⟩

#print axioms actualSYOriginalPreAndKaroubiFromConstructedOrlov85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
