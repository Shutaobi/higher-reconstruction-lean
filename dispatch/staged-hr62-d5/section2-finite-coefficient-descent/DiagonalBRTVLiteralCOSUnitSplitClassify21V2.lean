import HigherReconstruction.BarTriangular

/-! Classify the actual split at the same position used on insertion
sites. A singleton containing this chosen occurrence is forced to be
the first or last block, never a different occurrence of the unit. -/
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {A : Type*}

theorem cosSelectedUnit_splitPosition21 (l r p s : List A) (u : A)
    (h : (p,s) ∈ splits (l++[u]++r)) :
    (l.length < p.length → u ∈ p) ∧ (p.length ≤ l.length → u ∈ s) := by
  have atUnit : (l++(u::r))[l.length]? = some u := by
    calc
      _ = (u::r)[l.length-l.length]? := List.getElem?_append_right (Nat.le_refl _)
      _ = (u::r)[0]? := congrArg (fun j : ℕ => (u::r)[j]?) (Nat.sub_self _)
      _ = some u := List.getElem?_cons_zero
  have flat : p++s = l++(u::r) := by
    simpa only [List.append_assoc] using mem_splits.mp h
  have atSplit : (p++s)[l.length]? = some u := flat.symm ▸ atUnit
  exact ⟨fun hp => List.mem_of_getElem?
      ((List.getElem?_append_left (l₁:=p) (l₂:=s) hp).symm.trans atSplit),
    fun hp => List.mem_of_getElem?
      ((List.getElem?_append_right (l₁:=p) (l₂:=s) hp).symm.trans atSplit)⟩

theorem cosSelectedUnit_leftSingleton21 (l r p s : List A) (u : A)
    (h : (p,s) ∈ splits (l++[u]++r)) (hi : l.length < p.length) (hp : p.length=1) :
    l=[] ∧ (p,s)=([u],r) := by
  have hl : l=[] := List.length_eq_zero_iff.mp (by omega)
  have hf : p++s = [u]++r := by
    simpa only [hl,List.nil_append] using mem_splits.mp h
  obtain ⟨ep,es⟩ := List.append_inj hf (show p.length = ([u] : List A).length from hp)
  exact ⟨hl,Prod.ext ep es⟩

theorem cosSelectedUnit_rightSingleton21 (l r p s : List A) (u : A)
    (h : (p,s) ∈ splits (l++[u]++r)) (hi : p.length ≤ l.length) (hs : s.length=1) :
    r=[] ∧ (p,s)=(l,[u]) := by
  have ht := congrArg List.length (mem_splits.mp h)
  simp only [List.length_append,List.length_cons,List.length_nil] at ht
  have hr : r=[] := List.length_eq_zero_iff.mp (by omega)
  have hp : p.length=l.length := by omega
  have hf : p++s = l++[u] := by
    simpa only [hr,List.append_nil] using mem_splits.mp h
  obtain ⟨ep,es⟩ := List.append_inj hf hp
  exact ⟨hr,Prod.ext ep es⟩

#print axioms cosSelectedUnit_splitPosition21
#print axioms cosSelectedUnit_leftSingleton21
#print axioms cosSelectedUnit_rightSingleton21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
