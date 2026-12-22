import HigherReconstruction.DiagonalBRTVModelNormalizedOrlovProjection31
import HigherReconstruction.MNOriginal

/-! The literal origination of the common marked route; no use of the
larger Original structure or an opaque route comparison. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar
open Periodic
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (s : Common E M K m)

theorem Common.marked_orlov_projection31 :
    s.marked.orlov = s.norm.comparison :=
  Models.normalized_orlov_projection31 s.comparison m s.norm

#print axioms Common.marked_orlov_projection31
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
