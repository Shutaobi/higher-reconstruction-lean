import HigherReconstruction.HHSharpTest
import HigherReconstruction.HHSharpExamples
import HigherReconstruction.HHSharpDVRModule

/-! # The three failures with the unrestricted simple-module tests of §4. -/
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

open HigherReconstruction.HHPrimitive
open HigherReconstruction.HHPrimitive.Intrinsic
open HigherReconstruction.HHPrimitive.COS

namespace TensorWords
variable (k) (d : ℤ)

set_option maxHeartbeats 800000 in
theorem matrix_test (h : 2 ≤ d) :
    Above (empty k).side d ∧ Above (single k d h).side d ∧
    ¬ Matrix (empty k).side (single k d h).side d := by
  obtain ⟨_,_,a,b,z,f,_⟩ := matrix_example k d h
  haveI := Unique.op_simple k
  let C := cells k PEmpty nilDegree nilNeg
  let D := cells k PUnit (oneDegree d) (oneNeg d h)
  exact ⟨Unique.cells_above C (Unique.field_local k) d a,
    Unique.cells_above D (Unique.field_local k) d b,
    Unique.cells_distinct C D (Unique.field_local k) rfl d z f⟩

set_option maxHeartbeats 800000 in
theorem depth_test (h : 3 ≤ d) :
    Above (single k d (geTwo h)).side d ∧ Above (pair k d h).side d ∧
    Matrix (single k d (geTwo h)).side (pair k d h).side d := by
  obtain ⟨_,_,a,b,f,g,_⟩ := depth_example k d h
  let C := cells k PUnit (oneDegree d) (oneNeg d (geTwo h))
  let D := cells k _ (twoDegree d) (twoNeg d h)
  exact ⟨Unique.cells_above C (Unique.field_local k) d a,
    Unique.cells_above D (Unique.field_local k) d b,
    Unique.cells_matrix C D (Unique.field_local k) rfl d (f.trans g.symm)⟩

end TensorWords

namespace Laurent
variable (k) (d : ℤ) (hd : 2 ≤ d)

theorem simple_tests :
    Above (plain k).side 1 ∧ Above (graded k d hd).side 1 ∧
    ∀ p, Matrix (plain k).side (graded k d hd).side p := by
  let C := (plainParam k).cells
  let D := (param k d hd).cells
  refine ⟨Unique.cells_above C (Unique.power_local k) 1 ?_,
    Unique.cells_above D (Unique.power_local k) 1 ?_,
    fun p => Unique.cells_matrix C D (Unique.power_local k) rfl p (same_ext k d hd p).finrank_eq⟩
  · exact fun i hi => (plain_ext k).2.2 i (by omega) (by omega)
  · exact fun i hi => (tensor_ext k d hd).2.2 i (by omega) (by omega)

theorem counterexample :
    (plain k).Concentrated (2-d) ∧ (graded k d hd).Concentrated (2-d) ∧
    Above (plain k).side d ∧ Above (graded k d hd).side d ∧
    (∀ p, Matrix (plain k).side (graded k d hd).side p) ∧
    Subsingleton ((plain_presents k).Graded (1-d)) ∧
    Nonempty (K k ≃ₗ[O k] (presents k d hd).Graded (1-d)) ∧
    ¬Module.Finite (O k) ((presents k d hd).Graded (1-d)) ∧
    ¬ Nonempty (Zigzag (side (plain k).side) (side (graded k d hd).side)) := by
  obtain ⟨a,b,m⟩ := simple_tests k d hd
  refine ⟨plain_cut k _ (by omega),cut k d hd,?_,?_,m,plain_vanish k _ (by omega),
    ⟨firstEquiv k d hd⟩,first_not_finite k d hd,
    Grading.no_path (plain k) _ _ (plain_other k _ (by omega)) (layer_nonzero k d hd)⟩
  · intro S T _ _ _ _ _ _ _ _ _ _ p hp
    exact a S T p (by omega)
  · intro S T _ _ _ _ _ _ _ _ _ _ p hp
    exact b S T p (by omega)

end Laurent

end HigherReconstruction.HHSharp
