import D5GeoKMBaseAwayC
import D5GeoKMActualDeterminant

/-! The D(c) inverse on the original completed K–M base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] [CharZero K]

def actualKMBaseAwayC (k : K) (i : {x : K // x^2 = -1}) :
    ChartAwayC (actual k i) ≃+* BaseAwayC (actual k i) :=
  kmBaseAwayC (actual k i) (kmActualDeterminantZero k i)

theorem actualKMBaseAwayC_scalar (k : K) (i : {x : K // x^2 = -1}) (r : Local.BaseRing k) :
    actualKMBaseAwayC k i (originalCCoeff (actual k i) r) = originalBaseC (actual k i) r :=
  kmBaseAwayC_scalar _ _ r

theorem actualKMBaseAwayC_symm_scalar (k : K) (i : {x : K // x^2 = -1})
    (r : Local.BaseRing k) :
    (actualKMBaseAwayC k i).symm (originalBaseC (actual k i) r) =
      originalCCoeff (actual k i) r :=
  kmBaseAwayC_symm_scalar _ _ r

theorem actualKMBaseAwayC_coord (k : K) (i : {x : K // x^2 = -1}) :
    actualKMBaseAwayC k i (originalCCoord (actual k i)) =
      (-originalBaseC (actual k i) (actual k i).e) *
        IsLocalization.Away.invSelf (S:=BaseAwayC (actual k i)) (actual k i).c :=
  kmBaseAwayC_coord _ _

#print axioms actualKMBaseAwayC
#print axioms actualKMBaseAwayC_scalar
#print axioms actualKMBaseAwayC_symm_scalar
#print axioms actualKMBaseAwayC_coord
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
