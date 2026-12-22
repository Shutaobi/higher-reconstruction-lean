import HigherReconstruction.DiagonalBRTVActualOriginalOrlovNamedBinding31
import HigherReconstruction.DiagonalBRTVNativeFoldOriginalSameRouteArrow31

/-! The same native strict Fold arrow at the actual Original.common.marked
endpoint.  Its comparison is the existing normalized Orlov inverse
with the exact named binding, not a newly chosen comparison, and the
target arrow is the direct cokernel of the actual strict source map. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
open CategoryTheory
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open FormalDiagonalHessian Characteristic.K.HExt.Polar
open BRTV BRTV.Source.Raw BRTV.KoszulBounded31
open Periodic
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)
set_option maxRecDepth 4700
variable {X Y : KoszulBounded31 (E.split m).normalized.potential}
variable (hX : ∀ i, Module.Projective (P k I) (X.base.cochain.X i))
variable (hY : ∀ i, Module.Projective (P k I) (Y.base.cochain.X i))

theorem marked_native_fold_same_orlov_direct31
    (N : Models.NormalizedOrlovNamedBinding31 a.original m a.normalization) (f : X ⟶ Y) :
    nativeFoldSameOrlovArrow31 a.common.marked (E.split_nz m) hX hY f ≫
        (nativeFoldSameOrlovDirectOnArrowIso31 a.common.marked (E.split_nz m) hY
          (marked_orlov_entryNorm_of_named_binding31 a N)).hom =
      (nativeFoldSameOrlovDirectOnArrowIso31 a.common.marked (E.split_nz m) hX
        (marked_orlov_entryNorm_of_named_binding31 a N)).hom ≫
          foldOriginalDirectCokArrow31 a.common.marked (Q:=X) (T:=Y) hX hY f :=
  nativeFoldSameOrlovArrow_direct31 a.common.marked (E.split_nz m)
    (Q:=X) (T:=Y) hX hY (marked_orlov_entryNorm_of_named_binding31 a N) f

#print axioms marked_native_fold_same_orlov_direct31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
end
