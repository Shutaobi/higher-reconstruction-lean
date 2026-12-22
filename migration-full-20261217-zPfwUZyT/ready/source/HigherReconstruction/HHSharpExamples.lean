import HigherReconstruction.HHSharpWordResolution
import HigherReconstruction.HHSharpWordFinite

/-!
# §4: neither the degree-d matrix nor the extra stage can be discarded.

All inequalities are cohomological. A section P_r is the quotient with cutoff −r.
The empty alphabet gives k via its canonical augmentation, not just an algebra with
the same H⁰. The sole residue simple in both comparisons is k.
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

namespace TensorWords
open HigherReconstruction.HHPrimitive.COS
variable (k)

def emptyEquiv : Words k PEmpty.{u+1} ≃ₐ[k] k := by
  refine AlgEquiv.ofBijective (aug k PEmpty) ⟨?_,fun a => ⟨a • 1,?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x e
    have h := join_split k PEmpty x
    have z : split k PEmpty x = 0 := by ext i; cases i
    rw [z,map_zero,e,zero_smul,zero_add] at h
    exact h.symm
  rw [map_smul,map_one,smul_eq_mul,mul_one]

abbrev nilDegree : PEmpty.{u+1} → ℤ := fun _ => -1
abbrev oneDegree (d : ℤ) : PUnit.{u+1} → ℤ := fun _ => 1 - d
def twoDegree (d : ℤ) : Option PUnit.{u+1} → ℤ
  | none => 1-d
  | some _ => 2-d

theorem nilNeg : ∀ i, nilDegree.{u} i ≤ -1 := fun _ => le_rfl
theorem oneNeg (d : ℤ) (h : 2 ≤ d) : ∀ i, oneDegree.{u} d i ≤ -1 := by
  intro i; unfold oneDegree; omega
theorem twoNeg (d : ℤ) (h : 3 ≤ d) : ∀ i, twoDegree.{u} d i ≤ -1 := by
  rintro (_|i) <;> rw [twoDegree] <;> omega

abbrev empty := graded k PEmpty nilDegree nilNeg
abbrev single (d : ℤ) (h : 2 ≤ d) := graded k PUnit (oneDegree d) (oneNeg d h)
abbrev pair (d : ℤ) (h : 3 ≤ d) := graded k _ (twoDegree d) (twoNeg d h)
abbrev emptyExt := Ext k PEmpty nilDegree nilNeg
abbrev singleExt (d : ℤ) (h : 2 ≤ d) := Ext k PUnit (oneDegree d) (oneNeg d h)
abbrev pairExt (d : ℤ) (h : 3 ≤ d) := Ext k _ (twoDegree d) (twoNeg d h)

theorem empty_gap (c : ℤ) : (empty k).Gap c :=
  narrow k _ _ _ c fun i => by cases i

theorem single_gap (d : ℤ) (h : 2 ≤ d) : (single k d h).Gap (2-d) :=
  narrow k _ _ _ _ fun _ => by unfold oneDegree;omega

theorem pair_gap (d : ℤ) (h : 3 ≤ d) : (pair k d h).Gap (3-d) :=
  narrow k _ _ _ _ (by rintro (_|i) <;> rw [twoDegree] <;> omega)

theorem single_rank (d : ℤ) (h : 2 ≤ d) : Module.finrank k (singleExt k d h d) = 1 := by
  apply (cells k PUnit _ (oneNeg d h)).rank_one (resolution_exact _ _ _ _) d (some PUnit.unit)
  · change 1-d-1 = -d;omega
  rintro (_|i) e
  · change (0:ℤ) = -d at e;omega
  cases i; rfl

theorem pair_rank (d : ℤ) (h : 3 ≤ d) : Module.finrank k (pairExt k d h d) = 1 := by
  apply (cells k _ _ (twoNeg d h)).rank_one (resolution_exact _ _ _ _) d (some none)
  · change 1-d-1 = -d;omega
  rintro (_|(_|i)) e
  · change (0:ℤ) = -d at e;omega
  · rfl
  · change 2-d-1 = -d at e;omega

theorem matrix_example (d : ℤ) (h : 2 ≤ d) :
    (empty k).Concentrated (2-d) ∧ (single k d h).Concentrated (2-d) ∧
    (∀ p, d < p → Subsingleton (emptyExt k p)) ∧
    (∀ p, d < p → Subsingleton (singleExt k d h p)) ∧
    Subsingleton (emptyExt k d) ∧ Module.finrank k (singleExt k d h d) = 1 ∧
    (empty k).W (1-d) = ⊥ ∧ (∃ x ∈ (single k d h).W (1-d), x ≠ 0) ∧
    ¬Nonempty (Zigzag (side (empty k).side) (side (single k d h).side)) := by
  have z := empty_gap k (1-d) (1-d) le_rfl (by omega)
  have a := letter_exists k _ _ (oneNeg d h) PUnit.unit
  refine ⟨Grading.concentrated _ (by omega) (empty_gap k _) (zeroPart _ _ _ _),
    Grading.concentrated _ (by omega) (single_gap k d h) (zeroPart _ _ _ _),
    vanish_above k _ _ _ d (by omega) (by intro i;cases i),
    vanish_above k _ _ _ d (by omega) (fun _ => le_rfl),?_,
    single_rank k d h,z,a,Grading.no_path _ _ _ z a⟩
  apply (cells k _ _ nilNeg).vanish (resolution_exact _ _ _ _)
  rintro (_|i)
  · change (0:ℤ) ≠ -d;omega
  · cases i

theorem geTwo {d : ℤ} (h : 3 ≤ d) : 2 ≤ d := by omega

set_option maxHeartbeats 1000000 in
theorem depth_example (d : ℤ) (h : 3 ≤ d) :
    (single k d (geTwo h)).Concentrated (3-d) ∧ (pair k d h).Concentrated (3-d) ∧
    (∀ p, d < p → Subsingleton (singleExt k d (geTwo h) p)) ∧
    (∀ p, d < p → Subsingleton (pairExt k d h p)) ∧
    Module.finrank k (singleExt k d (geTwo h) d) = 1 ∧
    Module.finrank k (pairExt k d h d) = 1 ∧
    (single k d (geTwo h)).W (2-d) = ⊥ ∧ (∃ x ∈ (pair k d h).W (2-d), x ≠ 0) ∧
    ¬Nonempty (Zigzag (side (single k d (geTwo h)).side) (side (pair k d h).side)) := by
  have hd : 2 ≤ d := by omega
  have z := single_gap k d hd (2-d) le_rfl (by omega)
  have a := letter_exists k _ _ (twoNeg d h) (some PUnit.unit)
  have gap : (single k d hd).Gap (3-d) :=
    fun i e t => single_gap k d hd i (by omega) t
  refine ⟨Grading.concentrated _ (by omega) gap (zeroPart _ _ _ _),
    Grading.concentrated _ (by omega) (pair_gap k d h) (zeroPart _ _ _ _),
    vanish_above k _ _ _ d (by omega) (fun _ => le_rfl),
    vanish_above k _ _ _ d (by omega) ?_,
    single_rank k d hd,pair_rank k d h,z,a,Grading.no_path _ _ _ z a⟩
  rintro (_|i) <;> rw [twoDegree]
  omega

set_option maxHeartbeats 600000 in
theorem all_finite (d : ℤ) (h : 3 ≤ d) (i : ℤ) :
    Module.Finite k ((empty k).W i) ∧ Module.Finite k ((single k d (geTwo h)).W i) ∧
    Module.Finite k ((pair k d h).W i) :=
  ⟨finite_layer _ _ _ _ _,finite_layer _ _ _ _ _,finite_layer _ _ _ _ _⟩

end TensorWords

end HigherReconstruction.HHSharp
