import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite intersections are taken among the original opens of one
scheme. In a fixed genuine chart, all face denominators are multiplied
in that chart's own ring, so their intersection is its one principal
open. This makes no pointwise-to-scheme or six-chart assertion. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u v

def nativeAtlasFiniteIntersection {X : Scheme.{u}} {I : Type v}
    (U : I → X.Opens) (s : Finset I) : X.Opens :=
  s.inf U

theorem nativeAtlasFiniteIntersection_le {X : Scheme.{u}} {I : Type v}
    (U : I → X.Opens) {s : Finset I} {i : I} (hi : i ∈ s) :
    nativeAtlasFiniteIntersection U s ≤ U i :=
  Finset.inf_le hi

theorem nativeAtlasFiniteIntersection_subset {X : Scheme.{u}} {I : Type v}
    (U : I → X.Opens) {s t : Finset I} (h : s ⊆ t) :
    nativeAtlasFiniteIntersection U t ≤ nativeAtlasFiniteIntersection U s :=
  Finset.inf_mono h

theorem nativeAtlasFiniteIntersection_preimage {X Y : Scheme.{u}} {I : Type v}
    (j : Y ⟶ X) (U : I → X.Opens) (s : Finset I) :
    j ⁻¹ᵁ (nativeAtlasFiniteIntersection U s) =
      nativeAtlasFiniteIntersection (fun i => j ⁻¹ᵁ (U i)) s :=
  Finset.comp_inf_eq_inf_comp (s:=s) (f:=U) (fun V : X.Opens => j ⁻¹ᵁ V)
    (fun _ _ => rfl) rfl

theorem nativeSpec_finitePrincipalIntersection {I : Type v} (A : CommRingCat.{u})
    (d : I → A) (s : Finset I) :
    nativeAtlasFiniteIntersection (X:=Spec A) (fun i => PrimeSpectrum.basicOpen (d i)) s =
      PrimeSpectrum.basicOpen (∏ i ∈ s, d i) := by
  classical
  unfold nativeAtlasFiniteIntersection
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, Finset.prod_empty, PrimeSpectrum.basicOpen_one]
  | @insert i s hi ih =>
    simp only [Finset.inf_insert, Finset.prod_insert hi, PrimeSpectrum.basicOpen_mul, ih]

theorem nativeAtlasFiniteIntersection_preimage_eq_principal
    {X : Scheme.{u}} {I : Type v} {A : CommRingCat.{u}} (j : Spec A ⟶ X)
    (U : I → X.Opens) (s : Finset I) (d : I → A)
    (principal : ∀ i ∈ s, j ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d i)) :
    j ⁻¹ᵁ (nativeAtlasFiniteIntersection U s) =
      PrimeSpectrum.basicOpen (∏ i ∈ s, d i) := by
  rw [nativeAtlasFiniteIntersection_preimage]
  calc
    _ = nativeAtlasFiniteIntersection (X:=Spec A) (fun i => PrimeSpectrum.basicOpen (d i)) s :=
      Finset.inf_congr rfl principal
    _ = _ := nativeSpec_finitePrincipalIntersection A d s

#print axioms nativeAtlasFiniteIntersection_le
#print axioms nativeAtlasFiniteIntersection_subset
#print axioms nativeAtlasFiniteIntersection_preimage
#print axioms nativeSpec_finitePrincipalIntersection
#print axioms nativeAtlasFiniteIntersection_preimage_eq_principal
end HigherReconstruction.D5ActualAffine
end
