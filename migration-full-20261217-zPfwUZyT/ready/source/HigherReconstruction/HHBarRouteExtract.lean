import HigherReconstruction.HHBarRouteArrow
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Taylor extraction from an unmarked coalgebra chain isomorphism. -/

namespace Route
variable {m : List A → Letters k A} {r : List B → Letters k B} (F : Route g h m r)

def terms (w : List A) : Letters k B := corestrict (F.e (word w))

theorem no_constant : F.terms [] = 0 := by
  rw [terms, word_nil, F.unit, ← word_nil, corestrict_word]

theorem expansion : expand F.terms = F.e.toLinearMap := by
  apply coal_eq (expand_is_coalgebra _) F.coal (expand_empty _) F.unit
  intro w
  rw [← LinearMap.comp_apply, corestrict_expand, taylor_word]
  cases w with
  | nil => exact F.no_constant.symm
  | cons => rfl

theorem grade_at (w : List A) : F.e (word w) ∈ Homogeneous k h (degree g w) := by
  have e := LinearMap.congr_fun (F.grade (degree g w)) (word w)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, project_grade _ (word_grade g w), if_pos rfl] at e
  change F.e.toLinearMap (word w) ∈ _
  rw [← e]
  apply (Finsupp.mem_supported' k _).mpr
  intro z hz
  change degree h (FreeMonoid.toList z) ≠ degree g w at hz
  change Finsupp.filter _ (F.e (word w)) z = 0
  rw [Finsupp.filter_apply, if_neg hz]

theorem graded : Graded g h F.terms := fun w _ => grade_core (F.grade_at w)

theorem letter_map (x : Letters k A) :
    F.e (letter x) = letter (unary F.terms x) := by
  have e : F.e.toLinearMap.comp letter = letter.comp (unary F.terms) := by
    rw [← F.expansion]
    apply Finsupp.lhom_ext
    intro a t
    rw [show Finsupp.single a t = t • Finsupp.single a (1:k) by simp,map_smul,map_smul]
    simp [letter_single]
  exact LinearMap.congr_fun e x

theorem erase (x : Letters k A) : corestrict (letter x) = x := by
  have e : (corestrict (k:=k) (A:=A)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i a
    simp [letter_single,corestrict_word]
  exact LinearMap.congr_fun e x

theorem left (x : Letters k A) :
    unary F.symm.terms (unary F.terms x) = x := by
  rw [← erase (unary _ _), ← F.symm.letter_map, ← F.letter_map]
  exact (congrArg corestrict (F.e.symm_apply_apply (letter x))).trans (erase x)

theorem bijective : Function.Bijective (unary F.terms) :=
  ⟨Function.LeftInverse.injective F.left, fun y => ⟨unary F.symm.terms y,F.symm.left y⟩⟩

theorem array_chain : (expand F.terms).comp (insertionBar g m) =
    (insertionBar h r).comp (expand F.terms) := by rw [F.expansion,F.chain]

end Route

#print axioms Route.expansion
#print axioms Route.graded
#print axioms Route.bijective
#print axioms Route.array_chain
end HigherReconstruction.Characteristic.Unfold
