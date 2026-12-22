import HigherReconstruction.BarVariation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-! COS (1.3): k is the nonzero middle arity; i is the number
of factors to its RIGHT. No finiteness or distinctness of labels. -/
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarVariation
open scoped BigOperators
variable {A : Type*}

def actualCOS13CutFromRight21 (w : List A) (k i : ℕ) : List A × List A × List A :=
  let p := w.length-k-i
  (w.take p,(w.drop p).take k,(w.drop p).drop k)

private theorem paperCut_round21 {w : List A} {q : List A × List A × List A}
    (h : q ∈ insertionSites w) : actualCOS13CutFromRight21 w q.2.1.length q.2.2.length = q := by
  rcases q with ⟨l,v,r⟩
  have e : w = l++(v++r) := by
    first | exact (mem_insertionSites.mp h).1.symm | exact (mem_insertionSites.mp h).1.symm.trans (List.append_assoc l v r)
  have len : w.length-v.length-r.length = l.length := by
    rw [e]; simp only [List.length_append]; omega
  change (w.take (w.length-v.length-r.length),(w.drop (w.length-v.length-r.length)).take v.length,
    (w.drop (w.length-v.length-r.length)).drop v.length) = (l,v,r)
  rw [len,e]
  simp only [List.take_left,List.drop_left]

private theorem paperCut_range21 (w : List A) {k i : ℕ} (hk : 1 ≤ k) (fit : k+i ≤ w.length) :
    let q := actualCOS13CutFromRight21 w k i
    q ∈ insertionSites w ∧ q.2.1.length=k ∧ q.2.2.length=i := by
  let p := w.length-k-i
  have bal : p+k+i=w.length := by dsimp [p]; omega
  have vm : ((w.drop p).take k).length=k := List.length_take_of_le (by rw [List.length_drop]; omega)
  have vr : ((w.drop p).drop k).length=i := by simp only [List.length_drop]; omega
  refine ⟨mem_insertionSites.mpr ⟨?_,?_⟩,vm,vr⟩
  · have flat : w.take p ++ ((w.drop p).take k ++ (w.drop p).drop k) = w := by
      rw [List.take_append_drop,List.take_append_drop]
    first | exact flat | exact (List.append_assoc _ _ _).trans flat
  · intro h
    have h' := congrArg List.length h
    change ((w.drop p).take k).length=0 at h'
    omega

theorem actualCOS13_originalSites_doubleSum21 {Y : Type*} [AddCommMonoid Y]
    (w : List A) (F : (List A × List A × List A) → Y) :
    ((insertionSites w).map F).sum =
      ∑ k ∈ Finset.Icc 1 w.length, ∑ i ∈ Finset.range (w.length-k+1), F (actualCOS13CutFromRight21 w k i) := by
  classical
  let S := (insertionSites w).toFinset
  let idx := fun q : (List A × List A × List A) => (q.2.1.length,q.2.2.length)
  let E := fun p : ℕ × ℕ => actualCOS13CutFromRight21 w p.1 p.2
  have back (q) (h : q ∈ S) : E (idx q) = q := paperCut_round21 (List.mem_toFinset.mp h)
  have inj : Set.InjOn idx (↑S) := fun a ha b hb e =>
    (back a ha).symm.trans ((congrArg E e).trans (back b hb))
  have ran (p : ℕ × ℕ) : p ∈ S.image idx ↔
      p.1 ∈ Finset.Icc 1 w.length ∧ p.2 ∈ Finset.range (w.length-p.1+1) := by
    obtain ⟨k,i⟩ := p
    constructor
    · intro h
      obtain ⟨⟨l,v,r⟩,hs,eq⟩ := Finset.mem_image.mp h
      have spec := mem_insertionSites.mp (List.mem_toFinset.mp hs)
      have len : l.length+v.length+r.length=w.length := by
        simpa only [List.length_append,Nat.add_assoc] using congrArg List.length spec.1
      have pos : 0 < v.length := List.length_pos_iff.mpr spec.2
      change (v.length,r.length) = (k,i) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_range.mpr (by omega)⟩
    · rintro ⟨hk,hi⟩
      obtain ⟨pos,le⟩ := Finset.mem_Icc.mp hk
      have bound := Finset.mem_range.mp hi
      have hc := paperCut_range21 w (k:=k) (i:=i) pos (by omega)
      exact Finset.mem_image.mpr ⟨E (k,i),List.mem_toFinset.mpr hc.1,Prod.ext hc.2.1 hc.2.2⟩
  calc
    _ = ∑ q ∈ S, F q := (List.sum_toFinset F (insertionSites_nodup w)).symm
    _ = ∑ q ∈ S, F (E (idx q)) := Finset.sum_congr rfl (fun q h => congrArg F (back q h).symm)
    _ = ∑ z ∈ S.image idx, F (E z) := (Finset.sum_image (f:=fun z => F (E z)) inj).symm
    _ = _ := Finset.sum_finset_product (S.image idx) (Finset.Icc 1 w.length)
      (fun k => Finset.range (w.length-k+1)) ran

#print axioms actualCOS13_originalSites_doubleSum21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable