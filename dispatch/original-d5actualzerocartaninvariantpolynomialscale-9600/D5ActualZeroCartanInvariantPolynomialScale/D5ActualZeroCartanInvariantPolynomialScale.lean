import D5ActualZeroCartanInvariantPolynomialRead
import D5ActualCartanPolynomialDilation
import Mathlib.Tactic.FinCases

/-! The same three polynomial central invariant coordinates intertwine
the doubled actual Cartan weight and the scalar dilation on the two
McKay variables. No change of labels or half-weight descent of an
isotypic bundle is built into this statement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina

open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K]

def actualZeroCartanMcKayPolynomialScale (s : K) : MvPolynomial Bool K →+* MvPolynomial Bool K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.C s * MvPolynomial.X j)

theorem actualZeroCartanInvariantPolynomialVar_scale (i s : K) (j : Fin 3) :
    actualZeroCartanMcKayPolynomialScale K s (actualZeroCartanInvariantPolyVar K i j) =
      (MvPolynomial.C s) ^ (2 * actualD5CartanFibreWeight j) * actualZeroCartanInvariantPolyVar K i j := by
  let a : MvPolynomial Bool K := MvPolynomial.X false
  let b : MvPolynomial Bool K := MvPolynomial.X true
  let t : MvPolynomial Bool K := MvPolynomial.C s
  let c : MvPolynomial Bool K := MvPolynomial.C i
  let h : MvPolynomial Bool K := MvPolynomial.C (1 / 2 : K)
  let d := actualZeroCartanMcKayPolynomialScale K s
  have da : d a = t * a := MvPolynomial.eval₂Hom_X' _ _ _
  have db : d b = t * b := MvPolynomial.eval₂Hom_X' _ _ _
  have dh : d h = h := MvPolynomial.eval₂Hom_C _ _ _
  have dc : d c = c := MvPolynomial.eval₂Hom_C _ _ _
  fin_cases j
  · change d (invariantX a b h) = t ^ 8 * invariantX a b h
    simp only [invariantX, map_mul, map_sub, map_pow, dh, da, db]
    ring
  · change d (invariantZ a b) = t ^ 4 * invariantZ a b
    simp only [invariantZ, map_pow, map_mul, da, db]
    ring
  · change d (invariantY a b c h) = t ^ 6 * invariantY a b c h
    simp only [invariantY, map_mul, map_add, map_pow, dc, dh, da, db]
    ring

#print axioms actualZeroCartanInvariantPolynomialVar_scale
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
end
