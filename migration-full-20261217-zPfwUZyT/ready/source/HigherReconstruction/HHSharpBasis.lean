import HigherReconstruction.HHSharpComponents

/-!
# Homogeneous coordinates with the unit as a basis vector

This construction does not assume that a degree component is finite
dimensional, or that the degree-zero algebra equals k.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open DGSide

structure Grading (k Q R : Type u) [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R] where
  W : ℤ → Submodule k Q
  π : Q →ₐ[k] R
  internal : DirectSum.IsInternal W
  unit : (1:Q) ∈ W 0
  product : ∀ {i j : ℤ} {x y : Q}, x ∈ W i → y ∈ W j → x*y ∈ W (i+j)
  nonpos : ∀ i, 0 < i → W i = ⊥
  kill : ∀ i, i ≠ 0 → ∀ x ∈ W i, π x = 0
  good : (1:Q) ≠ 0

namespace Grading
variable (D : Grading k Q R)

theorem exists_basis :
    ∃ b : Set Q, (1:Q) ∈ b ∧ (∀ x ∈ b, ∃ i, x ∈ D.W i) ∧
      LinearIndependent k ((↑) : b → Q) ∧ Submodule.span k b = ⊤ := by
  let t : Set Q := {x | ∃ i, x ∈ D.W i}
  have h : LinearIndepOn k id ({1} : Set Q) := (linearIndepOn_singleton_iff k).mpr D.good
  have ht : ({1} : Set Q) ⊆ t := Set.singleton_subset_iff.mpr ⟨0,D.unit⟩
  obtain ⟨b,sb,e,g,v⟩ := exists_linearIndepOn_id_extension h ht
  refine ⟨b,e (Set.mem_singleton 1),fun _ x => sb x,v,?_⟩
  apply top_unique
  rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top D.W).mp D.internal).2]
  exact iSup_le fun i x hx => g ⟨i,hx⟩

def chosen : Set Q := D.exists_basis.choose

abbrev Idx := ↥D.chosen

def basis : Module.Basis D.Idx k Q := by
  let b := D.chosen
  have li : LinearIndependent k ((↑) : b → Q) := D.exists_basis.choose_spec.2.2.1
  have s : Submodule.span k b = ⊤ := D.exists_basis.choose_spec.2.2.2
  have e : Set.range ((↑) : b → Q) = b := Set.ext fun q =>
    ⟨by rintro ⟨j,rfl⟩;exact j.property,fun h => ⟨⟨q,h⟩,rfl⟩⟩
  exact Module.Basis.mk li (by rw [e,s])

def unitIdx : D.Idx := ⟨1,D.exists_basis.choose_spec.1⟩

def wt (i : D.Idx) : ℤ := (D.exists_basis.choose_spec.2.1 i.val i.property).choose

theorem basis_val (i : D.Idx) : D.basis i = i.val := by
  rw [basis,Module.Basis.mk_apply]

theorem basis_mem (i : D.Idx) : D.basis i ∈ D.W (D.wt i) := by
  rw [basis_val]
  exact (D.exists_basis.choose_spec.2.1 i.val i.property).choose_spec

theorem basis_unit : D.basis D.unitIdx = (1:Q) := D.basis_val _

theorem support_of_mem {i : ℤ} {x : Q} (hx : x ∈ D.W i)
    {j : D.Idx} (hj : j ∈ (D.basis.repr x).support) : D.wt j = i := by
  letI := D.internal.chooseDecomposition
  have g : (D.basis.coord j).comp (At.part D.W (D.wt j)) = D.basis.coord j := by
    apply D.basis.ext
    intro a
    rw [LinearMap.comp_apply]
    by_cases h : D.wt a = D.wt j
    · exact congrArg (D.basis.coord j) (At.part_hit _ (h ▸ D.basis_mem a))
    · rw [At.part_miss _ (D.basis_mem a) h,map_zero]
      have ne : j ≠ a := fun e => h (congrArg D.wt e.symm)
      rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_of_ne ne]
  by_contra e
  have h := LinearMap.congr_fun g x
  rw [LinearMap.comp_apply,At.part_miss D.W hx (Ne.symm e),map_zero] at h
  exact Finsupp.mem_support_iff.mp hj h.symm

theorem repr_weight_of_single (j : D.Idx) : j ∈ (D.basis.repr (D.basis j)).support := by
  rw [Module.Basis.repr_self]
  exact Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same];exact one_ne_zero)

theorem wt_unit : D.wt D.unitIdx = 0 :=
  D.support_of_mem D.unit (by rw [← D.basis_unit];exact D.repr_weight_of_single _)

theorem wt_nonpos (i : D.Idx) : D.wt i ≤ 0 := by
  by_contra! h
  have m := D.basis_mem i
  rw [D.nonpos _ h,Submodule.mem_bot] at m
  exact D.basis.ne_zero i m

end Grading

end HigherReconstruction.HHSharp
