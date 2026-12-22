import HigherReconstruction.DiagonalBRTVOriginalTableRawSumAssociative31

/-! Endomorphisms of a literal table label, with the genuine raw graded
sum and outgoing-first composition. No distinguished triangles or
cohomology-level model are needed to form its endomorphism algebra. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV

open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) (A : S)

def actualTableRawEndRing31 : Ring (actualTableRawSum31 T A A) where
  __ := inferInstanceAs (AddCommGroup (actualTableRawSum31 T A A))
  one := actualTableRawSumId31 T A
  mul x y := actualTableRawSumMul31 T x y
  mul_one x := actualTableRawSumMul_rightUnit31 T x
  one_mul x := actualTableRawSumMul_leftUnit31 T x
  mul_assoc x y z := actualTableRawSumMul_assoc31 T x y z
  zero_mul x := by
    change actualTableRawSumMul31 T (0 : actualTableRawSum31 T A A) x = 0
    rw [map_zero,LinearMap.zero_apply]
  mul_zero x := map_zero (actualTableRawSumMul31 T x)
  left_distrib x y z := map_add (actualTableRawSumMul31 T x) y z
  right_distrib x y z := by
    change actualTableRawSumMul31 T (x+y) z =
      actualTableRawSumMul31 T x z + actualTableRawSumMul31 T y z
    rw [map_add,LinearMap.add_apply]

def actualTableRawEndAlgebra31 :
    letI := actualTableRawEndRing31 T A
    Algebra k (actualTableRawSum31 T A A) :=
  letI := actualTableRawEndRing31 T A
  Algebra.ofModule
    (fun r x y => by
      change actualTableRawSumMul31 T (r • x) y = r • actualTableRawSumMul31 T x y
      rw [map_smul,LinearMap.smul_apply])
    (fun r x y => map_smul (actualTableRawSumMul31 T x) r y)

#print axioms actualTableRawEndRing31
#print axioms actualTableRawEndAlgebra31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
