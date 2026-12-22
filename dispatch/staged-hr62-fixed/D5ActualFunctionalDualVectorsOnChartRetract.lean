import D5ActualFunctionalRankOneOnOpen
import D5ActualChartProjectedFrameVectorSections

/-! On the actual original frame, spanning of the actual dual section
module by the given global functionals produces the dual vectors for
their literal finite End-evaluation. The old chart projection remains
the one from the verified retract, not a newly chosen presentation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators

universe u v
variable {X : Scheme.{u}} {T : X.Modules}
variable {W V : X.Opens} {J : Type v} [Fintype J] [DecidableEq J]

theorem nativeActualFunctional_dualVectors_of_chartRetract
    (P : NativeActualChartFreeRetract T W J) (h : V ≤ W)
    {n : ℕ} (p : Fin n → (T ⟶ nativeStructureModule X))
    (gen : ∀ l : chartSections V T →ₗ[chartRing V] chartRing V,
      ∃ a : Fin n → chartRing V, ∀ x : chartSections V T,
        l x = ∑ i, a i * nativeActualFunctionalAt V (p i) x) :
    ∃ b : Fin n → chartSections V T, ∀ x : chartSections V T,
      (∑ i, nativeActualFunctionalAt V (p i) x • b i) = x := by
  classical
  let l (j : J) : chartSections V T →ₗ[chartRing V] chartRing V :=
    (LinearMap.proj j : (J → chartRing V) →ₗ[chartRing V] chartRing V).comp (P.inclusion V h)
  let w (j : J) := nativeActualChartProjectedFrameVector P V h j
  choose a ha using fun j : J => gen (l j)
  let b (i : Fin n) : chartSections V T := ∑ j : J, a j i • w j
  refine ⟨b, fun x => ?_⟩
  let f (i : Fin n) := nativeActualFunctionalAt V (p i) x
  change (∑ i : Fin n, f i • b i) = x
  calc
    _ = ∑ i : Fin n, ∑ j : J, (a j i * f i) • w j := by
      apply Finset.sum_congr rfl
      intro i _
      change f i • (∑ j : J, a j i • w j) = ∑ j : J, (a j i * f i) • w j
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      let R : CommRingCat.{u} := X.presheaf.obj (op V)
      have comm : f i * a j i = a j i * f i :=
        @mul_comm R (inferInstanceAs (CommMagma R)) (f i) (a j i)
      exact (mul_smul (f i) (a j i) (w j)).symm.trans
        (congrArg (fun r : chartRing V => r • w j) comm)
    _ = ∑ j : J, ∑ i : Fin n, (a j i * f i) • w j := Finset.sum_comm
    _ = ∑ j : J, l j x • w j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ha j x, Finset.sum_smul]
    _ = x := nativeActualChartProjectedFrameVector_sum P V h x

#print axioms nativeActualFunctional_dualVectors_of_chartRetract
end HigherReconstruction.D5ActualAffine
end
