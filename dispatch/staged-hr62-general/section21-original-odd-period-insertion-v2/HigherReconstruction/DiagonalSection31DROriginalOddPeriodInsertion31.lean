import HigherReconstruction.OddRoofFrames
import HigherReconstruction.OddRoofPathSupport
import HigherReconstruction.OddRoofBasis
import HigherReconstruction.HHBarMap

/-! Period-fixed Taylor operations commute with the Laurent involution
on the actual odd bar complex.  The insertion prefix still uses the
original suspended degree; only the commuting sign uses Laurent charge. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.HHBarMap

variable {k : Type*} [Field k]

private theorem periodWordMiddle31 {A : Type*} (e : A → ℤ)
    (l r : List A) (z : Letters k A) :
    parity e (word l * letter z * word r) =
      (koszulSign k (degree e l) * koszulSign k (degree e r)) •
        (word l * letter (push id e z) * word r) := by
  let M : Letters k A →ₗ[k] Words k A :=
    (rightMul (k:=k) (word r)).comp ((leftMul (k:=k) (word l)).comp letter)
  have h : (parity e).comp M =
      (koszulSign k (degree e l) * koszulSign k (degree e r)) •
        (M.comp (push id e)) := by
    apply Finsupp.lhom_ext
    intro a c
    change parity e (word l * letter (Finsupp.single a c) * word r) =
      (koszulSign k (degree e l) * koszulSign k (degree e r)) •
        (word l * letter (push id e (Finsupp.single a c)) * word r)
    rw [push_single]
    simp only [id_eq,letter_single,mul_smul_comm,smul_mul_assoc,← word_append,
      map_smul,parity_word,smul_smul,degree_append,koszulSign_add]
    have hd : degree e [a] = e a := by simp [degree]
    rw [hd]
    exact congrArg (fun t : k => t • word (k:=k) (l ++ [a] ++ r)) (by ring)
  exact LinearMap.congr_fun h z

private theorem periodScalarListSum31 {A T : Type*} (c : k) (xs : List T)
    (f : T → Words k A) :
    (xs.map (fun p => c • f p)).sum = c • (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Palette k I)

theorem fixedOddBar_commutes_period31 (U : Arrays P) (fixed : Fixed U) :
    Commute (parity (k:=k) (chargeQ : E P → ℤ)) (insertionBar (gr P) U) := by
  change (parity (k:=k) (chargeQ : E P → ℤ)).comp (insertionBar (gr P) U) =
    (insertionBar (gr P) U).comp (parity (chargeQ : E P → ℤ))
  apply ext_word
  intro w
  have hterm : ∀ p ∈ insertionSites w,
      (parity (chargeQ : E P → ℤ) ∘ insertAt (gr P) U) p =
        koszulSign k (degree chargeQ w) • insertAt (gr P) U p := by
    rintro ⟨l,m,r⟩ hp
    have hw : l ++ m ++ r = w := (mem_insertionSites.mp hp).1
    simp only [Function.comp_apply,insertAt,map_smul]
    rw [periodWordMiddle31, (fixed_iff U).mp fixed m,
      map_smul,mul_smul_comm,smul_mul_assoc,← hw]
    simp only [degree_append,koszulSign_add,smul_smul]
    exact congrArg (fun t : k => t • (word l * letter (U m) * word r)) (by ring)
  simp only [LinearMap.comp_apply,parity_word,map_smul,insertionBar_word,map_list_sum,List.map_map]
  exact (congrArg List.sum (List.map_congr_left hterm)).trans
    (periodScalarListSum31 (koszulSign k (degree chargeQ w))
      (insertionSites w) (insertAt (gr P) U))

#print axioms fixedOddBar_commutes_period31
end HigherReconstruction.OddRoof.Taylor.Prism
end
