import HigherReconstruction.DiagonalSelectedMarkedCOS
import HigherReconstruction.HHBCCommonObjectwise
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6200
variable {k A O : Type} [Field k] {H : Incidence A O} {x : O} {J : ℤ → Type}
  (P : AnchoredArrow k A (Sigma J) H x) (g : A → ℤ) (unit : O → A)
  (V : P.Valid g (susp J)) (M : Objectwise H g unit P.base)

/-- The named one-object-to-whole A∞ functor is literal on the given
Taylor rows: include the diagonal summand, not a newly chosen model. -/
def wholeTerms (w : List (Sigma J)) : Letters k A :=
  Corner.letters H x (P.arrow w)

theorem wholeTerms_expand :
    expand (wholeTerms P) = (Corner.incl H x).toLinearMap.comp (expand P.arrow) := by
  apply ext_word
  intro w
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [expand_word,expand_word,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_def,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  change letter (Corner.letters H x (P.arrow q)) =
    diagonal (Corner.letters H x) (letter (P.arrow q))
  rw [diagonal_letter]

include V M in
theorem wholeTerms_chain : CoalChain (susp J) g P.source P.base (wholeTerms P) := by
  intro w
  have h := M.corner_closed x
  calc
    _ = Corner.incl H x (expand P.arrow (insertionBar (susp J) P.source (word w))) := by
      rw [wholeTerms_expand]
      rfl
    _ = Corner.incl H x (insertionBar (g ∘ Subtype.val) P.target (expand P.arrow (word w))) := by
      exact congrArg (Corner.incl H x) (V.chain w)
    _ = insertionBar g P.base (Corner.incl H x (expand P.arrow (word w))) :=
      LinearMap.congr_fun (Corner.insertion H x g P.base h) _
    _ = _ := by rw [wholeTerms_expand]; rfl

theorem wholeTerms_strict (u : Sigma J) (s : Strict u (M.corner_unit x) P.arrow) :
    Strict u (unit x) (wholeTerms P) := by
  constructor
  · rw [wholeTerms,s.unit,Corner.letters,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rfl
  · intro w hw hl
    rw [wholeTerms,s.higher w hw hl,map_zero]

#print axioms wholeTerms_expand
#print axioms wholeTerms_chain
#print axioms wholeTerms_strict
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
