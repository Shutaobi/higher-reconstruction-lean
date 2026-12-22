import HigherReconstruction.HHSharpRegular
import HigherReconstruction.HHSharpWeights

/-!
# §4, second example: the matrix in every degree and the good-truncation test

No formality, Ext-vanishing or basis hypothesis is needed beyond the field
and the chosen integer d≥2. The map used for the cone is left multiplication
by the ordinary parameter t on the regular right module in both cases.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

open HigherReconstruction.HHPrimitive.COS
variable (d : ℤ) (hd : 2 ≤ d)

def param : Parameter (graded k d hd) where
  a := base k (t k)
  mem := base_mem k d _
  image := π_base k _

theorem tensor_exact : (param k d hd).cells.Exact :=
  Parameter.exact_of _ (t_injective k) (t_kernel k)

theorem tensor_ext : (param k d hd).Pattern :=
  Parameter.pattern _ (tensor_exact k d hd)

def same_ext (p : ℤ) : (plainParam k).Ext p ≃ₗ[k] (param k d hd).Ext p :=
  ((plainParam k).cells.extEquiv (plain_exact k) p).trans
    (((param k d hd).cells.extEquiv (tensor_exact k d hd) p).symm)

theorem finite_example :
    (plain k).Concentrated (2-d) ∧ (graded k d hd).Concentrated (2-d) ∧
    (plainParam k).Pattern ∧ (param k d hd).Pattern ∧
    (∀ p, Nonempty ((plainParam k).Ext p ≃ₗ[k] (param k d hd).Ext p)) ∧
    (plain k).W (1-d) = ⊥ ∧ (graded k d hd).W (1-d) = (Power k 0).restrictScalars k ∧
    Nonempty (K k ≃ₗ[O k] Power k 0) ∧ ¬ Module.Finite (O k) (Power k 0) ∧
    ¬Nonempty (Zigzag (side (plain k).side) (side (graded k d hd).side)) := by
  have z : (plain k).W (1-d) = ⊥ := plain_other k _ (by omega)
  exact ⟨plain_cut k _ (by omega),cut k d hd,plain_ext k,tensor_ext k d hd,
    fun p => ⟨same_ext k d hd p⟩,z,layer_one k d hd,⟨powerEquiv k 0⟩,
    power_not_finite k 0,Grading.no_path _ _ _ z (layer_nonzero k d hd)⟩

end HigherReconstruction.HHSharp.Laurent
