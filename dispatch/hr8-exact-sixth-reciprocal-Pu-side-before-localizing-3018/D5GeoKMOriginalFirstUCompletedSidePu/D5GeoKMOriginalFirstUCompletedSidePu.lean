import D5GeoKMOriginalFirstUWireSide
import D5GeoKMOriginalFirstWireAmbientSideRead
import D5GeoKMOriginalFirstVCompletedWireSide
import D5GeoKMWireSideChangeToMatching

/-! The sixth chart denominator is read on the actual completed
reciprocal U side, not on an inverted V-overlap. The original finite
product Pu uses precisely the five original marked completed roots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open HROriginalWireBase HROriginalFirstVWireSide HROriginalWireSideRead WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
open scoped BigOperators
universe u

private theorem mapWireSide_rev {R S : Type u} [CommRing R] [CommRing S] (d : KMOverlap.Side R)
    (f : R →+* S) : mapSide d.rev f = (mapSide d f).rev := by
  cases d
  rfl

variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev OriginalUOneVarChart := Chart (originalUWireSide K)
abbrev ActualUCompletedChart := Chart (KMOverlap.actual c i).rev

theorem originalUCompletedSide_eq_actualRev :
    mapSide (originalUWireSide K) (wireToActualCompletedTarget c i.1 i.2) =
      (KMOverlap.actual c i).rev :=
  (mapWireSide_rev (originalVWireSide K) (wireToActualCompletedTarget c i.1 i.2)).trans
    (congrArg KMOverlap.Side.rev (originalVCompletedSide_eq_actual c i))

def originalUCompletedFromSide : OriginalUOneVarChart (K := K) →+* ActualUCompletedChart c i :=
  sideChangeToMatching (originalUWireSide K) (wireToActualCompletedTarget c i.1 i.2)
    (KMOverlap.actual c i).rev (originalUCompletedSide_eq_actualRev c i)

theorem originalUCompletedFromSide_C (a : HROriginalWireBase.Surface K) :
    originalUCompletedFromSide c i (sideBase (originalUWireSide K) a) =
      sideBase (KMOverlap.actual c i).rev (wireToActualCompletedTarget c i.1 i.2 a) :=
  sideChangeToMatching_C (originalUWireSide K) (wireToActualCompletedTarget c i.1 i.2)
    (KMOverlap.actual c i).rev (originalUCompletedSide_eq_actualRev c i) a

theorem originalUCompletedFromSide_X :
    originalUCompletedFromSide c i (coord (originalUWireSide K)) = coord (KMOverlap.actual c i).rev :=
  sideChangeToMatching_X (originalUWireSide K) (wireToActualCompletedTarget c i.1 i.2)
    (KMOverlap.actual c i).rev (originalUCompletedSide_eq_actualRev c i)

def originalUSidePu (K : Type u) [Field K] : OriginalUOneVarChart (K := K) :=
  ∏ j : Fin 5, (1 + originalWireSideRawWire K (originalUWireSide K) (MvPolynomial.C (root K j)) *
    coord (originalUWireSide K))

theorem originalUSidePu_read (K : Type u) [Field K] :
    originalWireSideAmbientCoeff K (originalUWireSide K) (oldUPu K) = originalUSidePu K := by
  simp only [oldUPu, oldULambda, originalUSidePu, map_prod, map_add, map_one, map_mul,
    originalWireSideAmbientCoeff_root, originalWireSideAmbientCoeff_u]

def actualUCompletedPu : ActualUCompletedChart c i :=
  ∏ j : Fin 5, (1 + sideBase (KMOverlap.actual c i).rev (originalVCompletedRoots c j) *
    coord (KMOverlap.actual c i).rev)

theorem originalUCompletedFromSide_Pu :
    originalUCompletedFromSide c i (originalUSidePu K) = actualUCompletedPu c i := by
  have hroot (j : Fin 5) :
      wireToActualCompletedTarget c i.1 i.2
        (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (root K j))) =
        originalVCompletedRoots c j :=
    originalVCompleteRead_root c i j
  simp only [originalUSidePu, actualUCompletedPu, map_prod, map_add, map_one, map_mul,
    originalWireSideRawWire, RingHom.comp_apply, originalUCompletedFromSide_C,
    originalUCompletedFromSide_X, hroot]

#print axioms originalUCompletedSide_eq_actualRev
#print axioms originalUCompletedFromSide_C
#print axioms originalUCompletedFromSide_X
#print axioms originalUSidePu_read
#print axioms originalUCompletedFromSide_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
