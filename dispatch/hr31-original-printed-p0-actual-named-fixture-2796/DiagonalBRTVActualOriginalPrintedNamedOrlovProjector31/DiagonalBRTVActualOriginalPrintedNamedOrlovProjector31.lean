import HigherReconstruction.DiagonalBRTVActualOriginalOrlovNamedBinding31
import HigherReconstruction.DiagonalBRTVOriginalPrintedSameOrlovOnK31

/-! Specialize the exact old-Orlov readback of the printed projector to
the original marked fixture. The identical PV alpha and its chosen
inverse are retained; the binding is the same existing comparison,
not a new condition on the printed primitive. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
open CategoryTheory
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar PointRecovery.Morita
open BRTV BRTV.Source.Raw
open Periodic
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)
set_option maxRecDepth 4700

theorem marked_printed_old_orlov_projector_on_same_K31
    (N : Models.NormalizedOrlovNamedBinding31 a.original m a.normalization) :
    let U := a.common.marked
    let nz := E.split_nz m
    let C := marked_orlov_entryNorm_of_named_binding31 a N
    Table.degreeZero (U.singular.model.dg.zcomp (zero_add (0 : ℤ))
      (frozenPrintedSameKIncRight31 U nz) (frozenPrintedSameKRetRight31 U nz)) =
    U.singular.model.dg.comp (zero_add (0 : ℤ))
      (frozenPrintedOldOrlovIncOnK31 U nz C) (frozenPrintedOldOrlovRetOnK31 U nz C) :=
  frozenPrintedOldOrlovProjectorOnK_read31 a.common.marked (E.split_nz m)
    (marked_orlov_entryNorm_of_named_binding31 a N)

#print axioms marked_printed_old_orlov_projector_on_same_K31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
end
