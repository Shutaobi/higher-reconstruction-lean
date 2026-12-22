import HigherReconstruction.HHSharpGap
import HigherReconstruction.HHSharpExt

/-!
# §4, first example: the free algebra graded by negative letter degrees

A word is literally a member of the free monoid; the algebra uses
finite-support linear combinations. The augmentation is its empty
word coefficient, and the grading is independent of any auxiliary
basis used by the normalized bar resolution.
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
variable (k I) (g : I → ℤ) (neg : ∀ i, g i ≤ -1)

theorem empty_one : coeff (k:=k) ([] : List I) 1 = 1 := by
  classical
  rw [← word_nil,coeff_word,if_pos rfl]

theorem empty_mul (x y : Words k I) : coeff [] (x*y) = coeff [] x * coeff [] y := by
  classical
  have left (u : List I) : (coeff []).comp (LinearMap.mul k (Words k I) (word u)) =
      (LinearMap.mul k k (coeff [] (word u))).comp (coeff []) := by
    apply ext_word
    intro v
    change coeff (k:=k) [] (word u * word v) = coeff [] (word u) * coeff [] (word v)
    rw [← word_append,coeff_word,coeff_word,coeff_word]
    cases u <;> simp
  have right : (coeff []).comp (LinearMap.mulRight k y) =
      (LinearMap.mulRight k (coeff [] y)).comp (coeff []) := by
    apply ext_word
    exact fun u => LinearMap.congr_fun (left u) y
  exact LinearMap.congr_fun right x

def aug : Words k I →ₐ[k] k where
  toFun := coeff []
  map_add' := map_add _
  map_zero' := map_zero _
  map_one' := empty_one k I
  map_mul' := empty_mul k I
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,map_smul,empty_one,smul_eq_mul,mul_one];rfl

theorem aug_cons (a : I) (l : List I) : aug k I (word (a::l)) = 0 := by
  classical
  change coeff (k:=k) [] (word (a::l)) = 0
  rw [coeff_word,if_neg (by simp)]

theorem internal : DirectSum.IsInternal (Homogeneous k g) := by
  apply internal_of_weight_projection _ (HigherReconstruction.BarTriangular.project g)
  · let L := ⨆ i, Homogeneous k g i
    have e : L.mkQ = 0 := by
      apply ext_word
      intro w
      rw [LinearMap.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact (le_iSup (Homogeneous k g) (degree g w)) (word_grade g w)
    apply top_unique
    intro x _
    rw [← Submodule.Quotient.mk_eq_zero]
    exact LinearMap.congr_fun e x
  · intro i x hx
    rw [project_grade i hx,if_pos rfl]
  · intro i j ne x hx
    rw [project_grade i hx,if_neg ne]

theorem no_word (n : ℤ) (h : ∀ w : List I, degree g w ≠ n) : Homogeneous k g n = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  apply Finsupp.ext
  intro w
  by_contra ne
  exact h (FreeMonoid.toList w) ((Finsupp.mem_supported k x).mp hx
    (Finsupp.mem_support_iff.mpr ne))

def graded (neg : ∀ i, g i ≤ -1) : Grading k (Words k I) k where
  W := Homogeneous k g
  π := aug k I
  internal := internal k I g
  unit := word_grade g []
  product := fun x y => grade_mul x y
  nonpos n hn := no_word k I g n fun w => by
    have := degree_le_length g neg w
    omega
  kill i ne x hx := by
    by_contra hn
    have e : degree g [] = i := (Finsupp.mem_supported k x).mp hx
      (Finsupp.mem_support_iff.mpr (show x (FreeMonoid.ofList []) ≠ 0 from hn))
    exact ne e.symm
  good h := one_ne_zero ((empty_one k I).symm.trans ((congrArg (coeff []) h).trans (map_zero _)))

theorem zeroPart : (graded k I g neg).ZeroPart := by
  constructor
  · intro r
    exact ⟨r • 1,by rw [map_smul,map_one,smul_eq_mul,mul_one]⟩
  · intro x hx he
    apply Finsupp.ext
    intro w
    by_contra ne
    have e : degree g (FreeMonoid.toList w) = 0 := (Finsupp.mem_supported k x).mp hx
      (Finsupp.mem_support_iff.mpr ne)
    have bound := degree_le_length g neg (FreeMonoid.toList w)
    have h : (FreeMonoid.toList w).length = 0 := by omega
    have nw : w = FreeMonoid.ofList [] := congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp h)
    rw [nw] at ne
    exact ne he

theorem narrow (c : ℤ) (h : ∀ i, g i < c) : (graded k I g neg).Gap c := by
  intro n hn ne
  refine no_word k I g n ?_
  intro w
  cases w with
  | nil =>
    simp only [degree,List.map_nil,List.sum_nil]
    omega
  | cons a l =>
    have bd := degree_le_length g neg l
    have ha := h a
    change g a + degree g l ≠ n
    omega

end TensorWords

end HigherReconstruction.HHSharp
