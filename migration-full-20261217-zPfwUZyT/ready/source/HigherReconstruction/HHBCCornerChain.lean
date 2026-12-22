import HigherReconstruction.HHBCCornerRead
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
open BarTriangular BarCoderivation BarVariation HHBarMap
open scoped Classical
universe u
variable {k A B O : Type u} [Field k]
variable (H : Incidence A O) (J : Incidence B O) (t : O)

theorem expansion (f : List A → Letters k B) (hf : Closed H J t f) :
    (incl J t).toLinearMap.comp (expand (rows H J t f)) =
      (expand f).comp (incl H t).toLinearMap := by
  apply ext_word
  intro w
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [incl_word,expand_word,expand_word,HHPrimitive.Cut.cuts_map,map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s _
  change diagonal (letters J t) (letter (rows H J t f s)) = letter (f (s.map Subtype.val))
  rw [diagonal_letter,read H J t f hf]

variable (g : A → ℤ) (m : Ops k A) (hm : Closed H H t m)

theorem grade_map (w : List (End H t)) : degree g (w.map Subtype.val) = degree (g ∘ Subtype.val) w := by
  simp only [degree,List.map_map]

include hm in
theorem insertion :
    (incl H t).toLinearMap.comp (insertionBar (g ∘ Subtype.val) (atObject H t m)) =
      (insertionBar g m).comp (incl H t).toLinearMap := by
  apply ext_word
  intro w
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [incl_word,insertionBar_word,insertionBar_word,HHPrimitive.Cut.sites_map,map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,s,r⟩ _
  simp only [Function.comp_apply,insertAt,map_smul,map_mul,grade_map]
  rw [incl_word,incl_word]
  have q : incl H t (letter (atObject H t m s)) = letter (m (s.map Subtype.val)) := by
    rw [incl,diagonal_letter,read_self H t m hm]
  rw [q]

include hm in
theorem chain (h : B → ℤ) (n : Ops k B) (hn : Closed J J t n)
    (f : List A → Letters k B) (hf : Closed H J t f) (fchain : CoalChain g h m n f) :
    CoalChain (g ∘ Subtype.val) (h ∘ Subtype.val)
      (atObject H t m) (atObject J t n) (rows H J t f) := by
  intro w
  apply incl_inj J t
  have e := expansion H J t f hf
  have l := insertion H t g m hm
  have r := insertion J t h n hn
  calc
    _ = expand f (insertionBar g m (incl H t (word w))) :=
      (LinearMap.congr_fun e _).trans (congrArg (expand f) (LinearMap.congr_fun l _))
    _ = insertionBar h n (expand f (incl H t (word w))) := by rw [incl_word];exact fchain _
    _ = _ :=
      (congrArg (insertionBar h n) (LinearMap.congr_fun e _).symm).trans
        (LinearMap.congr_fun r _).symm

#print axioms expansion
#print axioms insertion
#print axioms chain
end HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
end
