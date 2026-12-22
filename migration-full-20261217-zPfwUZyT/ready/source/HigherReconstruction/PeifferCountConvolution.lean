import HigherReconstruction.PeifferCountBar
import HigherReconstruction.HHBarKoszulPoint
/-! # Actual length-two target: from a twisting equation to a full bar chain map -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300

variable (r : Ops k B)

def bil : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B where
  toFun x := {
    toFun := fun y => taylor r (letter x * letter y)
    map_add' := by intro y z; rw [map_add,mul_add,map_add]
    map_smul' := by intro a y; rw [map_smul,mul_smul_comm,map_smul];rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change taylor r (letter (x+y) * letter z) =
      taylor r (letter x * letter z) + taylor r (letter y * letter z)
    rw [map_add,add_mul,map_add]
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    change taylor r (letter (a • x) * letter z) = a • taylor r (letter x * letter z)
    rw [map_smul,smul_mul_assoc,map_smul]

theorem bil_apply (x y : Letters k B) :
    bil r x y = taylor r (letter x * letter y) := rfl

theorem bil_single (x y : B) : bil r (Finsupp.single x 1) (Finsupp.single y 1) = r [x,y] := by
  rw [bil_apply,letter_single,letter_single,one_smul,one_smul,← word_append,taylor_word]
  rfl

theorem part (a : B) (w : List B) :
    conv (bil r) corestrict corestrict (word (a::w)) =
      bil r (Finsupp.single a 1) (corestrict (word w)) := by
  rw [conv_word,splits,List.map_cons,List.sum_cons,List.map_map]
  rw [corestrict_word [],map_zero,LinearMap.zero_apply,zero_add]
  cases w with
  | nil => simp [splits,corestrict_word]
  | cons b w =>
    rw [splits,List.map_cons,List.sum_cons,List.map_map]
    have e : ((splits w).map (fun x => bil r (corestrict (word (a::b::x.1)))
        (corestrict (word x.2)))).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨⟨l,t⟩,_,rfl⟩ := List.mem_map.mp hz
      simp [corestrict_word]
    simp only [Function.comp_def]
    rw [e,add_zero,corestrict_word [a]]

theorem two (hr : ∀ w, 2 < w.length → r w = 0) :
    taylor r = (unary r).comp corestrict + conv (bil r) corestrict corestrict := by
  apply ext_word
  intro w
  rw [LinearMap.add_apply,LinearMap.comp_apply,taylor_word]
  match w with
  | [] => simp [corestrict_word,conv_word,splits]
  | [a] => simp [part,corestrict_word]
  | [a,b] => simp [part,corestrict_word,bil_single]
  | a::b::c::w => simp [part,corestrict_word,hr (a::b::c::w) (by simp)]

theorem at_word (hr : ∀ w, 2 < w.length → r w = 0) (f : List A → Letters k B)
    (empty : f [] = 0) (w : List A) :
    taylor r (expand f (word w)) = unary r (f w) +
      ((splits w).map fun q => bil r (f q.1) (f q.2)).sum := by
  have tc (w : List A) : taylor f (word w) = f w := by
    rw [taylor_word]; cases w <;> simp [empty]
  rw [← LinearMap.comp_apply,two r hr,LinearMap.add_comp,LinearMap.comp_assoc,
    conv_pre _ _ _ (expand_is_coalgebra f),corestrict_expand]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,conv_word,tc]

#print axioms at_word

end HigherReconstruction.ContactDescent.Small.Bridge

