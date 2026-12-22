import D5ActualOriginalCechCoefficientOnMorphism
import D5ActualOriginalCechSectionDifferential

/-! Functoriality of the same original signed horizontal cochains
under a literal sheaf-module morphism. In the named comparison one
may put q=j⁰ without assuming any Čech or derived conclusion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N)
variable (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalCechCochainsOnMorphism (n : ℕ) :
    NativeD5OriginalCechSectionSlots K M V n →+ NativeD5OriginalCechSectionSlots K N V n where
  toFun c s := nativeD5OriginalCechCoefficientOnMorphism K q V s.val (c s)
  map_zero' := funext fun s => map_zero (nativeD5OriginalCechCoefficientOnMorphism K q V s.val)
  map_add' c y := funext fun s => map_add (nativeD5OriginalCechCoefficientOnMorphism K q V s.val) (c s) (y s)

theorem nativeD5OriginalCechCochainsOnMorphism_differential
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K M V n) :
    nativeD5OriginalCechCochainsOnMorphism K q V (n + 1)
        (nativeD5OriginalCechSectionDifferential K M V n c) =
      nativeD5OriginalCechSectionDifferential K N V n
        (nativeD5OriginalCechCochainsOnMorphism K q V n c) := by
  funext s
  let A := chartSections V (nativeD5OriginalCechCoefficientSheaf K M s.val)
  let B := chartSections V (nativeD5OriginalCechCoefficientSheaf K N s.val)
  let R : A →+ B := nativeD5OriginalCechCoefficientOnMorphism K q V s.val
  let z := nativeD5OriginalCechCochainsOnMorphism K q V n c
  let g (i : Face s.val) : A :=
    (nativeD5OriginalCechCoefficientFace K M (Finset.erase_subset i.val s.val)).val.app
      (op V) (c (face s i))
  let k (i : Face s.val) : B :=
    (nativeD5OriginalCechCoefficientFace K N (Finset.erase_subset i.val s.val)).val.app
      (op V) (z (face s i))
  have square (i : Face s.val) : R (g i) = k i :=
    nativeD5OriginalCechCoefficientOnMorphism_face K q V (Finset.erase_subset i.val s.val)
      (c (face s i))
  calc
    R (nativeD5OriginalCechSectionDifferential K M V n c s) =
        R (∑ i : Face s.val, (sign s.val i.val • g i : A)) :=
      congrArg (fun x : A => R x) (nativeD5OriginalCechSectionDifferential_apply K M V n c s)
    _ = ∑ i : Face s.val, R (sign s.val i.val • g i) := by rw [map_sum]
    _ = ∑ i : Face s.val, (sign s.val i.val • k i : B) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, square i]
    _ = nativeD5OriginalCechSectionDifferential K N V n z s :=
      (nativeD5OriginalCechSectionDifferential_apply K N V n z s).symm

theorem nativeD5OriginalCechCochainsOnMorphism_closed
    (n : ℕ) (c : NativeD5OriginalCechSectionSlots K M V n)
    (closed : nativeD5OriginalCechSectionDifferential K M V n c = 0) :
    nativeD5OriginalCechSectionDifferential K N V n
      (nativeD5OriginalCechCochainsOnMorphism K q V n c) = 0 := by
  rw [← nativeD5OriginalCechCochainsOnMorphism_differential, closed, map_zero]

#print axioms nativeD5OriginalCechCochainsOnMorphism
#print axioms nativeD5OriginalCechCochainsOnMorphism_differential
#print axioms nativeD5OriginalCechCochainsOnMorphism_closed
end HigherReconstruction.D5ActualAffine
end
