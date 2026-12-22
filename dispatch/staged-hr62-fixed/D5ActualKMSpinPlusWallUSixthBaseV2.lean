import D5ActualKMSpinPlusWallParameter
import D5GeoKMUniversalSixthActualPolynomial

/-! Actual old sixth-chart coefficients on the spin-plus wall,
using its own u chart, Z=-b₃² and the same marked roots. The literal
P_u H denominator is a unit at u=0, so the potential sixth affine
piece is not an empty or guessed preimage. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial
universe u v
variable (K : Type u) [Field K]

def actualKMSpinPlusWallUVariable : OldUParam → Polynomial (ActualKMSpinPlusWallBase K)
  | .v => X
  | .z => -C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)))^2)
  | .root j => C (actualKMSpinPlusWallRead K (MvPolynomial.X j))

def actualKMSpinPlusWallUSixthBaseRead : OldUBase K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp ((actualKMSpinPlusWallRead K).comp MvPolynomial.C))
    (actualKMSpinPlusWallUVariable K)

theorem actualKMSpinPlusWallUSixthBaseRead_u :
    actualKMSpinPlusWallUSixthBaseRead K (oldUV K) = Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem actualKMSpinPlusWallUSixthBaseRead_Z :
    actualKMSpinPlusWallUSixthBaseRead K (oldUZ K) =
      -C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)))^2) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem actualKMSpinPlusWallUSixthBaseRead_root (j : Fin 5) :
    actualKMSpinPlusWallUSixthBaseRead K (oldURoot K j) =
      C (actualKMSpinPlusWallRead K (MvPolynomial.X j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

def actualKMSpinPlusWallUSixthDenom : Polynomial (ActualKMSpinPlusWallBase K) :=
  actualKMSpinPlusWallUSixthBaseRead K (oldUPu K * oldUH K)

theorem actualKMSpinPlusWallUSixthDenom_read_one
    {R : Type v} [CommRing R] (f : Polynomial (ActualKMSpinPlusWallBase K) →+* R)
    (h : f Polynomial.X = 0) :
    f (actualKMSpinPlusWallUSixthDenom K) = 1 := by
  let g := f.comp (actualKMSpinPlusWallUSixthBaseRead K)
  have hu : g (oldUV K) = 0 :=
    (congrArg (fun z => f z) (actualKMSpinPlusWallUSixthBaseRead_u K)).trans h
  have hLambda (j : Fin 5) : g (oldULambda K j) = 1 := by
    rw [oldULambda, map_add, map_one, map_mul, hu, mul_zero, add_zero]
  have hH : g (oldUH K) = 1 := by
    rw [oldUH, map_add, map_one, map_mul, map_pow, hu, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  change g (oldUPu K * oldUH K) = 1
  rw [map_mul, hH, mul_one, oldUPu, map_prod]
  simp only [hLambda, Finset.prod_const_one]

#print axioms actualKMSpinPlusWallUSixthBaseRead_u
#print axioms actualKMSpinPlusWallUSixthBaseRead_Z
#print axioms actualKMSpinPlusWallUSixthBaseRead_root
#print axioms actualKMSpinPlusWallUSixthDenom_read_one
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
