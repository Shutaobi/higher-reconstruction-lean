import HigherReconstruction.BarVariation

/-! Classify the original finite insertion sites relative to one fixed
occurrence of a letter. The site is located by its prefix and middle
lengths; another occurrence of the same letter is not substituted. -/
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation
variable {A : Type*}

theorem cosInsertionSite_uniqueLengths21 {w p c s p' c' s' : List A}
    (h : (p,c,s) ∈ insertionSites w) (h' : (p',c',s') ∈ insertionSites w)
    (hp : p.length = p'.length) (hc : c.length = c'.length) :
    (p,c,s) = (p',c',s') := by
  have e : p ++ (c ++ s) = p' ++ (c' ++ s') := by
    simpa only [List.append_assoc] using
      (mem_insertionSites.mp h).1.trans (mem_insertionSites.mp h').1.symm
  obtain ⟨ep,er⟩ := List.append_inj e hp
  obtain ⟨ec,es⟩ := List.append_inj er hc
  exact congrArg₂ Prod.mk ep (congrArg₂ Prod.mk ec es)

theorem cosSelectedUnit_sitePosition21 (l r p c s : List A) (u : A)
    (h : (p,c,s) ∈ insertionSites (l++[u]++r)) :
    (l.length < p.length → u ∈ p) ∧
    (p.length ≤ l.length → l.length < p.length+c.length → u ∈ c) ∧
    (p.length+c.length ≤ l.length → u ∈ s) := by
  have atUnit : (l++(u::r))[l.length]? = some u := by
    calc
      _ = (u::r)[l.length-l.length]? := List.getElem?_append_right (Nat.le_refl _)
      _ = (u::r)[0]? := congrArg (fun j : ℕ => (u::r)[j]?) (Nat.sub_self _)
      _ = some u := List.getElem?_cons_zero
  have flat : p ++ (c ++ s) = l++(u::r) := by
    simpa only [List.append_assoc] using (mem_insertionSites.mp h).1
  have atSite : (p ++ (c ++ s))[l.length]? = some u := flat.symm ▸ atUnit
  have atTail (hp : p.length ≤ l.length) : (c++s)[l.length-p.length]? = some u :=
    (List.getElem?_append_right (l₁:=p) (l₂:=c++s) hp).symm.trans atSite
  refine ⟨?_,?_,?_⟩
  · intro hp
    exact List.mem_of_getElem? ((List.getElem?_append_left (l₁:=p) (l₂:=c++s) hp).symm.trans atSite)
  · intro hp hc
    have e : l.length-p.length < c.length := by omega
    exact List.mem_of_getElem? ((List.getElem?_append_left (l₁:=c) (l₂:=s) e).symm.trans (atTail hp))
  · intro hs
    have hp : p.length ≤ l.length := by omega
    have e : c.length ≤ l.length-p.length := by omega
    exact List.mem_of_getElem? ((List.getElem?_append_right (l₁:=c) (l₂:=s) e).symm.trans (atTail hp))

private theorem cobListLast21 (l : List A) (h : l ≠ []) :
    ∃ p a, l = p++[a] := by
  induction l with
  | nil => exact (h rfl).elim
  | cons a l ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨[],a,rfl⟩
    · obtain ⟨p,b,e⟩ := ih hl
      exact ⟨a::p,b,congrArg (List.cons a) e⟩

theorem cosSelectedUnit_binarySite21 (l r p c s : List A) (u : A)
    (h : (p,c,s) ∈ insertionSites (l++[u]++r)) (hc : c.length = 2)
    (hi₀ : p.length ≤ l.length) (hi₁ : l.length < p.length+c.length) :
    (∃ a r', r = a::r' ∧ (p,c,s) = (l,[u,a],r')) ∨
      (∃ l' a, l = l'++[a] ∧ (p,c,s) = (l',[a,u],r)) := by
  have hi : p.length = l.length ∨ p.length+1 = l.length := by omega
  rcases hi with hi | hi
  · cases r with
    | nil =>
      have hlen := congrArg List.length (mem_insertionSites.mp h).1
      simp only [List.length_append,List.length_cons,List.length_nil] at hlen
      omega
    | cons a r =>
      have h' : (l,[u,a],r) ∈ insertionSites (l++[u]++a::r) :=
        mem_insertionSites.mpr ⟨by simp only [List.append_assoc,List.cons_append,List.nil_append],by simp⟩
      exact Or.inl ⟨a,r,rfl,cosInsertionSite_uniqueLengths21 h h' hi hc⟩
  · have hl : l ≠ [] := by
      intro e
      rw [e] at hi
      simp at hi
    obtain ⟨l',a,e⟩ := cobListLast21 l hl
    have hp : p.length = l'.length := by
      have hlen := congrArg List.length e
      simp only [List.length_append,List.length_cons,List.length_nil] at hlen
      omega
    have flat : l'++[a,u]++r = l++[u]++r := by
      simp only [e,List.append_assoc,List.cons_append,List.nil_append]
    have h' : (l',[a,u],r) ∈ insertionSites (l++[u]++r) :=
      mem_insertionSites.mpr ⟨flat,by simp⟩
    exact Or.inr ⟨l',a,e,cosInsertionSite_uniqueLengths21 h h' hp hc⟩

#print axioms cosInsertionSite_uniqueLengths21
#print axioms cosSelectedUnit_sitePosition21
#print axioms cosSelectedUnit_binarySite21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
