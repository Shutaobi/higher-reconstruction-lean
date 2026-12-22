import HigherReconstruction.D5GeoCartan

/-!
The exact split of the original five-root polynomial into odd and even
parts, with the marked root order unchanged. This is the algebraic
identity required to compare the original wire equation AC+BD with
the manuscript's affine contraction target after the sign change.
-/

open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial

open Weyl
universe u

def sigmaFive {R : Type u} [CommRing R] (b : Fin 5 → R) (n : ℕ) : R :=
  ∑ I ∈ (Finset.univ : Finset (Fin 5)).powersetCard n, ∏ i ∈ I, b i

private theorem sigmaFive_index1 :
    (Finset.univ : Finset (Fin 5)).powersetCard 1 = { {(0 : Fin 5)}, {(1 : Fin 5)}, {(2 : Fin 5)}, {(3 : Fin 5)}, {(4 : Fin 5)} } := by decide

theorem sigmaFive_eq1 {R : Type u} [CommRing R] (b : Fin 5 → R) :
    sigmaFive b 1 = b 0 + b 1 + b 2 + b 3 + b 4 := by
  rw [sigmaFive, sigmaFive_index1]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_singleton, add_assoc]


private theorem sigmaFive_index2 :
    (Finset.univ : Finset (Fin 5)).powersetCard 2 = { {(0 : Fin 5), (1 : Fin 5)}, {(0 : Fin 5), (2 : Fin 5)}, {(1 : Fin 5), (2 : Fin 5)}, {(0 : Fin 5), (3 : Fin 5)}, {(1 : Fin 5), (3 : Fin 5)}, {(2 : Fin 5), (3 : Fin 5)}, {(0 : Fin 5), (4 : Fin 5)}, {(1 : Fin 5), (4 : Fin 5)}, {(2 : Fin 5), (4 : Fin 5)}, {(3 : Fin 5), (4 : Fin 5)} } := by decide

theorem sigmaFive_eq2 {R : Type u} [CommRing R] (b : Fin 5 → R) :
    sigmaFive b 2 = b 0 * b 1 + b 0 * b 2 + b 1 * b 2 + b 0 * b 3 + b 1 * b 3 + b 2 * b 3 + b 0 * b 4 + b 1 * b 4 + b 2 * b 4 + b 3 * b 4 := by
  rw [sigmaFive, sigmaFive_index2]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton, add_assoc]


private theorem sigmaFive_index3 :
    (Finset.univ : Finset (Fin 5)).powersetCard 3 = { {(0 : Fin 5), (1 : Fin 5), (2 : Fin 5)}, {(0 : Fin 5), (1 : Fin 5), (3 : Fin 5)}, {(0 : Fin 5), (2 : Fin 5), (3 : Fin 5)}, {(1 : Fin 5), (2 : Fin 5), (3 : Fin 5)}, {(0 : Fin 5), (1 : Fin 5), (4 : Fin 5)}, {(0 : Fin 5), (2 : Fin 5), (4 : Fin 5)}, {(1 : Fin 5), (2 : Fin 5), (4 : Fin 5)}, {(0 : Fin 5), (3 : Fin 5), (4 : Fin 5)}, {(1 : Fin 5), (3 : Fin 5), (4 : Fin 5)}, {(2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} } := by decide

theorem sigmaFive_eq3 {R : Type u} [CommRing R] (b : Fin 5 → R) :
    sigmaFive b 3 = b 0 * b 1 * b 2 + b 0 * b 1 * b 3 + b 0 * b 2 * b 3 + b 1 * b 2 * b 3 + b 0 * b 1 * b 4 + b 0 * b 2 * b 4 + b 1 * b 2 * b 4 + b 0 * b 3 * b 4 + b 1 * b 3 * b 4 + b 2 * b 3 * b 4 := by
  rw [sigmaFive, sigmaFive_index3]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton, add_assoc, mul_assoc]


private theorem sigmaFive_index4 :
    (Finset.univ : Finset (Fin 5)).powersetCard 4 = { {(0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5)}, {(0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (4 : Fin 5)}, {(0 : Fin 5), (1 : Fin 5), (3 : Fin 5), (4 : Fin 5)}, {(0 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)}, {(1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} } := by decide

theorem sigmaFive_eq4 {R : Type u} [CommRing R] (b : Fin 5 → R) :
    sigmaFive b 4 = b 0 * b 1 * b 2 * b 3 + b 0 * b 1 * b 2 * b 4 + b 0 * b 1 * b 3 * b 4 + b 0 * b 2 * b 3 * b 4 + b 1 * b 2 * b 3 * b 4 := by
  rw [sigmaFive, sigmaFive_index4]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton, add_assoc, mul_assoc]


private theorem sigmaFive_index5 :
    (Finset.univ : Finset (Fin 5)).powersetCard 5 = { {(0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} } := by decide

theorem sigmaFive_eq5 {R : Type u} [CommRing R] (b : Fin 5 → R) :
    sigmaFive b 5 = b 0 * b 1 * b 2 * b 3 * b 4 := by
  rw [sigmaFive, sigmaFive_index5]
  simp (disch := decide) only [Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton, mul_assoc]


theorem sigmaFive_product {R : Type u} [CommRing R] (b : Fin 5 → R) :
    sigmaFive b 5 = orbitProduct b := by
  simp only [sigmaFive_eq5, orbitProduct, Fin.prod_univ_five, mul_assoc]

theorem exactFiveRoot_evenOdd {R : Type u} [CommRing R] (b : Fin 5 → R) (y : R) :
    (familyF b).eval y =
      y * (y ^ 2 + sigmaFive b 2 * y + sigmaFive b 4) ^ 2 -
        (sigmaFive b 1 * y ^ 2 + sigmaFive b 3 * y + sigmaFive b 5) ^ 2 := by
  rw [familyF, Polynomial.eval_prod, Fin.prod_univ_five,
    sigmaFive_eq1, sigmaFive_eq2, sigmaFive_eq3, sigmaFive_eq4, sigmaFive_eq5]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem exactFiveRoot_divided {R : Type u} [CommRing R] [IsDomain R] (b : Fin 5 → R) (y : R)
    (hy : y ≠ 0) :
    (familyG b).eval y =
      (y ^ 2 + sigmaFive b 2 * y + sigmaFive b 4) ^ 2 -
        y * (sigmaFive b 1 * y + sigmaFive b 3) ^ 2 -
        2 * sigmaFive b 5 * (sigmaFive b 1 * y + sigmaFive b 3) := by
  apply mul_left_cancel₀ hy
  rw [family_eval, exactFiveRoot_evenOdd, family_zero, ← sigmaFive_product]
  ring

#print axioms sigmaFive_product
#print axioms exactFiveRoot_evenOdd
#print axioms exactFiveRoot_divided

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
