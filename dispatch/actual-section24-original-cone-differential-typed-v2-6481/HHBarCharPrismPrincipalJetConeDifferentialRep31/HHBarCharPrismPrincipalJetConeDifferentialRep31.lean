import HigherReconstruction.HHBarCharPrismPrincipalJetConePair31
import HigherReconstruction.HHBarCharPrismPrincipalJetComplex31

/-! The signed cone differential on the same two representatives, and
commutation with the exact original f. No claim of quasi or relative HH. -/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower
universe u v

variable {R : Type u} [CommRing R] {D E : Cochain.{u,v} R} (f : Chain D E) (r : R) (n : ℤ)

theorem principalScalarJetChainApp_comm_mk31 (x : D.X n) :
    (principalScalarJetCochain31 E r).d n
        (principalScalarJetTermMap31 D E r n n (f.app n) (principalScalarReduction31 D r n x)) =
      principalScalarJetTermMap31 D E r (n + 1) (n + 1) (f.app (n + 1))
        ((principalScalarJetCochain31 D r).d n (principalScalarReduction31 D r n x)) := by
  change principalScalarReduction31 E r (n + 1) (E.d n (f.app n x)) =
    principalScalarReduction31 E r (n + 1) (f.app (n + 1) (D.d n x))
  rw [f.comm]

theorem principalScalarConePair_d_mk31 (y : E.X n) (x : D.X (n + 1)) :
    principalScalarConePair31 f r (n + 1)
      ((principalScalarJetCochain31 (mappingCone f) r).d n
        (principalScalarReduction31 (mappingCone f) r n (y, x))) =
    ((show principalScalarTerm31 E r (n + 1) from
      (principalScalarJetCochain31 E r).d n (principalScalarReduction31 E r n y)) +
      principalScalarJetTermMap31 D E r (n + 1) (n + 1) (f.app (n + 1))
        (principalScalarReduction31 D r (n + 1) x),
      -((principalScalarJetCochain31 D r).d (n + 1) (principalScalarReduction31 D r (n + 1) x))) := by
  change principalScalarConePair31 f r (n + 1)
      (principalScalarReduction31 (mappingCone f) r (n + 1)
        (E.d n y + f.app (n + 1) x, -(D.d (n + 1) x))) =
    (principalScalarReduction31 E r (n + 1) (E.d n y) +
      principalScalarReduction31 E r (n + 1) (f.app (n + 1) x),
      -principalScalarReduction31 D r (n + 1 + 1) (D.d (n + 1) x))
  rw [principalScalarConePair_mk31, map_add, map_neg]

#print axioms principalScalarJetChainApp_comm_mk31
#print axioms principalScalarConePair_d_mk31
end HigherReconstruction.DiagonalTriangle
