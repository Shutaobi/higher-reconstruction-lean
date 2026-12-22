import D5GeoActualCartanDeformationCoordinates
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum

/-! Equality of the literal five deformation coefficients gives
equality of the multiset of squared roots, with multiplicities.
The bijection between fibres gives the actual permutation even
where squares repeat; no separation or genericity is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open scoped BigOperators
universe u v
variable {K : Type u} [Field K]

theorem actualD5DeformationCoordinates_eq_familyF_and_product {b c : Vec K}
    (h : actualD5DeformationCoordinates b = actualD5DeformationCoordinates c) :
    familyF b = familyF c ∧ orbitProduct b = orbitProduct c := by
  constructor
  · rw [actualD5_familyF_deformationCoordinates b, actualD5_familyF_deformationCoordinates c, h]
  · exact congrFun h 4

def actualD5SquaredRoots (b : Vec K) : Multiset K :=
  (Finset.univ : Finset Index).val.map (fun i => b i^2)

theorem actualD5_familyF_roots (b : Vec K) : (familyF b).roots = actualD5SquaredRoots b := by
  calc
    _ = ((actualD5SquaredRoots b).map (fun a => Polynomial.X - Polynomial.C a)).prod.roots := by
      rw [familyF, actualD5SquaredRoots, Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    _ = _ := Polynomial.roots_multiset_prod_X_sub_C _

private theorem finite_permutation_of_multiset {I : Type u} {A : Type v} [Fintype I]
    {f g : I → A} (h : (Finset.univ : Finset I).val.map f = (Finset.univ : Finset I).val.map g) :
    ∃ e : Equiv.Perm I, ∀ i, g (e i) = f i := by
  classical
  have hcard (a : A) :
      Fintype.card {i : I // f i = a} = Fintype.card {i : I // g i = a} := by
    have hc := congrArg (Multiset.count a) h
    rw [Multiset.count_map, Multiset.count_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change ((Finset.univ : Finset I).val.filter (fun i => f i = a)).card =
      ((Finset.univ : Finset I).val.filter (fun i => g i = a)).card
    have hf : (fun i => f i = a) = (fun i => a = f i) :=
      funext fun _ => propext eq_comm
    have hg : (fun i => g i = a) = (fun i => a = g i) :=
      funext fun _ => propext eq_comm
    simpa only [← hf, ← hg] using hc
  let e (a : A) : {i : I // f i = a} ≃ {i : I // g i = a} :=
    Fintype.equivOfCardEq (hcard a)
  let perm : I ≃ I := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨perm, fun i => (e (f i) ⟨i, rfl⟩).2⟩

theorem actualD5DeformationCoordinates_eq_squared_permutation {b c : Vec K}
    (h : actualD5DeformationCoordinates b = actualD5DeformationCoordinates c) :
    ∃ e : Equiv.Perm Index, ∀ i, c (e i)^2 = b i^2 := by
  have hF := (actualD5DeformationCoordinates_eq_familyF_and_product h).1
  have hr : actualD5SquaredRoots b = actualD5SquaredRoots c := by
    rw [← actualD5_familyF_roots, ← actualD5_familyF_roots, hF]
  exact finite_permutation_of_multiset hr

#print axioms actualD5DeformationCoordinates_eq_familyF_and_product
#print axioms actualD5_familyF_roots
#print axioms actualD5DeformationCoordinates_eq_squared_permutation
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
