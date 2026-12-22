import HigherReconstruction.DiagonalBRTVActualNormalizedOrlovNamedBinding31
import HigherReconstruction.MSLeg

/-! Specialize the exact normalized named binding to the existing
Original.common.marked by the original model's definitional chain. -/
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar
open BRTV.Source.Raw
open Periodic
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)

def marked_orlov_entryNorm_of_named_binding31
    (N : Models.NormalizedOrlovNamedBinding31 a.original m a.normalization) :
    OriginalOrlovEntryNormalization31 a.common.marked (E.split_nz m) :=
  Models.normalizedOrlovEntryNorm_of_binding31 a.original m a.normalization N

#print axioms marked_orlov_entryNorm_of_named_binding31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
end
