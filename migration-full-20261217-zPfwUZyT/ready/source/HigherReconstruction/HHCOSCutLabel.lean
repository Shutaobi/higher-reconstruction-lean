import HigherReconstruction.HHCOSCutRead
import HigherReconstruction.HHBarStageDetermination
import HigherReconstruction.HHBarCanonicalGrade
import HigherReconstruction.HHBarComparePath

/-!
# A genuine model of a quotient gives coordinates on each homogeneous class

The total unary quasi-isomorphism in the good-cut construction is
upgraded to a degreewise bijection. The primitive of a boundary can be
projected into its required degree because the quotient grading is internal.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}

variable {P : DGSide U Q} {c : ℤ} {h : c ≤ 0}
  {T : Words k B →ₗ[k] P.Trunc c} {F : Letters k B →ₗ[k] P.Trunc c}
  (a : P.IsTruncationModel h N T F)


include a in
theorem cut_taylor : Taylor N (P.truncW c) (P.truncD c) T := by
  obtain ⟨_,_,z,g,u,s,_,b,_⟩ := a
  exact ⟨z,g,u,s,b⟩

include a in
theorem cut_letter (x : Letters k B) : T (letter x) = F x := by
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := a
  exact r x

variable (n : ∀ b, N.m [b] = 0)

theorem cut_class_zero (x : Top k N.g (-1)) :
    projectTrunc P h (classes (cut_taylor a) n (-1) x) = N.proj x.val := by
  change P.truncπ h (T (letter x.val)) = N.proj x.val
  rw [cut_letter a,model_augmentation h a]

theorem cut_class_injective (i : ℤ) :
    Function.Injective (classes (cut_taylor a) n i) := by
  obtain ⟨inj,_⟩ := (Unary.minimal_iff rfl).mp (model_quasi h a)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [classes,LinearMap.comp_apply,At.zero_iff] at hx
  obtain ⟨v,_,e⟩ := hx
  change P.truncD c v = T (letter x.val) at e
  rw [cut_letter a] at e
  exact Subtype.ext (inj x.val v e.symm)

def cut_part (g : B → ℤ) (i : ℤ) (x : Letters k B) : Top k g i :=
  ⟨Word.weight k g i x, (Finsupp.mem_supported k _).mpr (by
    intro b hb
    change g b = i
    by_contra e
    have h := Finsupp.mem_support_iff.mp hb
    rw [Word.weight_val,if_neg e] at h
    exact h rfl)⟩

theorem cut_class_surjective (i : ℤ) :
    Function.Surjective (classes (cut_taylor a) n i) := by
  letI := (P.trunc_internal c).chooseDecomposition
  obtain ⟨_,sur⟩ := (Unary.minimal_iff rfl).mp (model_quasi h a)
  intro z
  obtain ⟨y,rfl⟩ := (At.boundaries (P.truncW c) (P.truncD c) (i+1)).mkQ_surjective z
  obtain ⟨x,v,e⟩ := sur y.val y.property.2
  refine ⟨cut_part N.g i x,?_⟩
  rw [classes,LinearMap.comp_apply,eq_comm,← sub_eq_zero,← map_sub,At.zero_iff]
  refine ⟨At.part (P.truncW c) (i+1-1) v,At.part_mem _ _ _,?_⟩
  change P.truncD c _ = y.val - T (letter (Word.weight k N.g i x))
  rw [cut_letter a,model_part h a,At.part_d _ _ (fun _ _ g => P.trunc_grade c g)]
  have ey : y.val ∈ P.truncW c (i+1) := y.property.1
  have eq := congrArg (At.part (P.truncW c) (i+1)) e
  rw [map_add,At.part_hit _ ey] at eq
  exact eq_sub_of_add_eq' eq

theorem cut_classes_bijective (i : ℤ) :
    Function.Bijective (classes (cut_taylor a) n i) :=
  ⟨cut_class_injective a n i,cut_class_surjective a n i⟩

end HigherReconstruction.HHPrimitive.COS
