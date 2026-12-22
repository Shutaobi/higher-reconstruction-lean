import HigherReconstruction.PeifferCountConvolution
/-! # The two sides of the reduced identity are in the same genuine integer fibre -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300

open Characteristic Characteristic.Unfold
variable {g : A → ℤ} {h : B → ℤ} {i : ℤ}
    {f : List A → Letters k B} {m : Ops k A} {r : Ops k B}

theorem by_degree {V : Type*} [AddCommGroup V] [Module k V]
    (u v : Words k A →ₗ[k] V) {x : Words k A} (hx : x ∈ BarTriangular.Homogeneous k g i)
    (e : ∀ w, degree g w = i → u (word w) = v (word w)) : u x = v x := by
  have dec : x = x.sum fun w a => a • word (FreeMonoid.toList w) := by
    refine (Finsupp.sum_single x).symm.trans (Finsupp.sum_congr ?_)
    intro j _
    change MonoidAlgebra.single j _ = _ • MonoidAlgebra.single j (1:k)
    rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  rw [dec,map_finsuppSum,map_finsuppSum]
  apply Finsupp.sum_congr
  intro j hj
  rw [map_smul,map_smul,e (FreeMonoid.toList j) ((Finsupp.mem_supported k _).mp hx hj)]

theorem inserted (hm : Minimal g m) (w : List A) :
    insertionBar g m (word w) ∈ BarTriangular.Homogeneous k g (degree g w+1) := by
  rw [insertionBar_word]
  have aux {U : Submodule k (Words k A)} (l : List (Words k A))
      (h : ∀ y ∈ l, y ∈ U) : l.sum ∈ U := by
    induction l with
    | nil => exact U.zero_mem
    | cons a t ih =>
      rw [List.sum_cons]
      exact U.add_mem (h _ List.mem_cons_self) (ih fun _ hz => h _ (List.mem_cons_of_mem _ hz))
  apply aux
  intro y hy
  obtain ⟨⟨l,b,r⟩,mem,rfl⟩ := List.mem_map.mp hy
  obtain ⟨e,_⟩ := mem_insertionSites.mp mem
  subst w
  rw [degree_append,degree_append,show degree g l + degree g b + degree g r + 1 =
    degree g l + (degree g b + 1) + degree g r by omega]
  exact Submodule.smul_mem _ _ (grade_mul (grade_mul (word_grade _ l)
    (letter_grade (hm.grade b))) (word_grade _ r))

theorem left_mem (hm : Minimal g m) (hf : Graded g h f) (w : List A) :
    taylor f (insertionBar g m (word w)) ∈ Fiber k h (degree g w+1) := by
  rw [← corestrict_expand,LinearMap.comp_apply]
  apply fiber_iff.mpr
  apply grade_core
  apply map_mem_of_single
  intro t ht
  have e : degree g (FreeMonoid.toList t) = degree g w + 1 :=
    (Finsupp.mem_supported k _).mp (inserted hm w) ht
  rw [← e]
  exact expand_word_grade _ _ _ hf (FreeMonoid.toList t)

theorem right_mem (hr : Form h 1 (insertionBar h r)) (hf : Graded g h f) (w : List A) :
    taylor r (expand f (word w)) ∈ Fiber k h (degree g w+1) := by
  rw [← corestrict_insertion h,LinearMap.comp_apply]
  exact fiber_iff.mpr (grade_core (hr.grade (expand_word_grade _ _ _ hf w)))

theorem detect (hf : Graded g h f)
    (e : ∀ w, taylor f (insertionBar g m (word w)) = taylor r (expand f (word w))) :
    (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f) := by
  symm
  apply (corestrict_defect_iff _ _ _ hf (insertion_odd _ _) (insertion_odd _ _)).mp
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,defect,LinearMap.sub_apply,map_sub,LinearMap.zero_apply,
    sub_eq_zero,LinearMap.comp_apply,LinearMap.comp_apply,
    ← LinearMap.comp_apply corestrict (insertionBar h r),corestrict_insertion,
    ← LinearMap.comp_apply corestrict (expand f),corestrict_expand]
  exact (e w).symm

#print axioms inserted
#print axioms left_mem
#print axioms detect

end HigherReconstruction.ContactDescent.Small.Bridge

