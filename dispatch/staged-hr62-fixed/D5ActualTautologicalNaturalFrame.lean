import D5ActualNaturalFrameFromVectorReads
import D5ActualTautologicalChartBasis

/-! If the same evaluated paths are a basis on each smaller genuine
open of U, their coordinate equivalences form one actual natural frame.
Separate choices of a basis proof do not change its vectors. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} [Fintype I] [DecidableEq I]
variable {U : X.Opens}

private theorem actualBasis_equivFun_symm_single
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis I R M) (i : I) :
    b.equivFun.symm (Pi.single i (1 : R)) = b i := by
  simpa only [Module.Basis.ofEquivFun_equivFun] using
    (congrFun (Module.Basis.coe_ofEquivFun b.equivFun) i).symm

def nativeActualTautologicalNaturalFrame
    (j₀ : nativeStructureModule X ⟶ T) (word : I → (T ⟶ T))
    (basisProof : ∀ (V : X.Opens), V ≤ U →
      ∃ b : Module.Basis I (chartRing V) (chartSections V T),
        ∀ i, b i = nativeActualTautologicalColumn j₀ (word i) V) :
    NativeActualChartFreeRetract T U I := by
  let B (V : X.Opens) (h : V ≤ U) : Module.Basis I (chartRing V) (chartSections V T) :=
    Classical.choose (basisProof V h)
  have B_read (V : X.Opens) (h : V ≤ U) (i : I) :
      B V h i = nativeActualTautologicalColumn j₀ (word i) V :=
    Classical.choose_spec (basisProof V h) i
  refine nativeActualChartFreeRetract_of_naturalFrameVectors (fun V h => (B V h).equivFun) ?_
  intro V W hVU hWV i
  rw [actualBasis_equivFun_symm_single, actualBasis_equivFun_symm_single, B_read, B_read]
  exact nativeActualTautologicalColumn_restrict j₀ (word i) V W hWV

#print axioms nativeActualTautologicalNaturalFrame
end HigherReconstruction.D5ActualAffine
end
