import HigherReconstruction.HHCOSWindowPresentation
import HigherReconstruction.HHBarCharRaw
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A homogeneous basis including the unit for nonzero dg algebras

The grading is an internal algebraic direct sum. No finite-dimensionality is
required, and no basis choices appear among the hypotheses.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
universe u
variable {k : Type u} [Field k] {X : AlgebraDG k}


structure HomBasis (X : AlgebraDG k) where
  I : Type u
  b : Module.Basis I k X.T
  g : I → ℤ
  grade : ∀ i, b i ∈ X.W (g i + 1)
  u₀ : I
  unit : b u₀ = 1

namespace HomBasis
variable (B : HomBasis X)


def choose (X : AlgebraDG k) [Nontrivial X.T] : HomBasis X := by
  let t := {x : X.T | ∃ i, x ∈ X.W i}
  have one : {(1:X.T)} ⊆ t := Set.singleton_subset_iff.mpr ⟨0,X.valid.unit⟩
  have span : ⊤ ≤ Submodule.span k t := by
    have whole := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      X.valid.grading).2
    rw [← whole]
    exact iSup_le fun i x hx => Submodule.subset_span ⟨i,hx⟩
  let lin : LinearIndepOn k id {(1:X.T)} := LinearIndepOn.singleton k one_ne_zero
  let I := lin.extend one
  let b := Module.Basis.extendLe lin one span
  let unit : I := ⟨1,lin.subset_extend one (Set.mem_singleton 1)⟩
  have ok : ∀ i, ∃ j, b i ∈ X.W j :=
    fun i => Module.Basis.extendLe_subset lin one span (Set.mem_range_self i)
  refine ⟨I,b,fun i => Classical.choose (ok i)-1,?_,unit,Module.Basis.extendLe_apply_self _ _ _ _⟩
  intro i
  rw [sub_add_cancel]
  exact Classical.choose_spec (ok i)

theorem unique (i : B.I) {j : ℤ} (h : B.b i ∈ X.W j) : B.g i + 1 = j := by
  by_contra ne
  exact B.b.ne_zero i ((X.hit h).symm.trans (X.miss ne (B.grade i)))

theorem nonpos (h : X.Nonpositive) (i : B.I) : B.g i ≤ -1 := by
  by_contra ng
  have hi := B.grade i
  rw [h _ (by omega), Submodule.mem_bot] at hi
  exact B.b.ne_zero i hi

theorem unitGrade : B.g B.u₀ = -1 := by
  have e := B.unique B.u₀ (show B.b B.u₀ ∈ X.W 0 by rw [B.unit]; exact X.valid.unit)
  omega

theorem coord_project (i : B.I) :
    (B.b.coord i).comp (X.projection (B.g i+1)) = B.b.coord i := by
  apply B.b.ext
  intro j
  rw [LinearMap.comp_apply]
  by_cases h : B.g j+1 = B.g i+1
  · rw [← h,X.hit (B.grade j)]
  · have ne : j ≠ i := fun eq => h (congrArg (fun t => B.g t+1) eq)
    rw [X.miss h (B.grade j),map_zero]
    change 0 = B.b.repr (B.b j) i
    rw [Module.Basis.repr_self,Finsupp.single_eq_of_ne ne.symm]

theorem support {j : ℤ} {x : X.T} (hx : x ∈ X.W j)
    (i : B.I) (hi : i ∈ (B.b.repr x).support) : B.g i + 1 = j := by
  by_contra h
  apply (Finsupp.mem_support_iff.mp hi)
  change B.b.coord i x = 0
  rw [← B.coord_project i,LinearMap.comp_apply,X.miss (Ne.symm h) hx,map_zero]

def ev : Letters k B.I ≃ₗ[k] X.T := B.b.repr.symm

theorem ev_single (i : B.I) : B.ev (Finsupp.single i 1) = B.b i := by
  rw [ev,← B.b.repr_self i,LinearEquiv.symm_apply_apply]

#print axioms choose
#print axioms support
end HomBasis
end HigherReconstruction.HHPrimitive.COS

