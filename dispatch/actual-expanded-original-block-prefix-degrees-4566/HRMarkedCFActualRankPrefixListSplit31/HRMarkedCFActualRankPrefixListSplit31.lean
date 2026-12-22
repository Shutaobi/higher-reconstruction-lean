import HigherReconstruction.HRMarkedCFActualRankInversionPrefix31
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A concrete ordered tensor prefix computes exactly the sum of
its actual preceding homogeneous degrees. This makes it possible to
collapse a contiguous original inner block without changing τ. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

theorem cfActualListPrefix_split31 {V : Type} (l : List V) (i : Fin l.length) :
    l = l.take i.val ++ l.get i :: l.drop (i.val+1) := by
  calc
    l = l.take i.val ++ l.drop i.val := (List.take_append_drop i.val l).symm
    _ = l.take i.val ++ l.get i :: l.drop (i.val+1) := by
      simp only [List.drop_eq_getElem_cons i.isLt,List.get_eq_getElem]

theorem cfActualRankPrefix_of_split31 {V : Type} [Fintype V] [DecidableEq V]
    (rank : V → ℕ) (d : V → ℤ) (p q : List V) (v : V)
    (hs : (p++v::q).Pairwise (fun a b => rank a < rank b))
    (hn : (p++v::q).Nodup) (ha : (p++v::q).toFinset=Finset.univ) :
    cfActualRankPrefix31 rank d v = (p.map d).sum := by
  obtain ⟨_,hsq,H⟩ := List.pairwise_append.mp hs
  let f : V → ℤ := fun w => cfActualRankPrefixBit31 rank w v*d w
  have hl : p.map f = p.map d := by
    apply List.map_congr_left
    intro w hw
    have hh := H w hw v List.mem_cons_self
    simp [f,cfActualRankPrefixBit31,hh]
  have hr : (v::q).map f = (v::q).map (fun _ => (0:ℤ)) := by
    apply List.map_congr_left
    intro w hw
    have hn : ¬ rank w < rank v := by
      rcases List.mem_cons.mp hw with e|e
      · subst w
        exact lt_irrefl _
      · exact not_lt.mpr ((List.pairwise_cons.mp hsq).1 w e).le
    simp [f,cfActualRankPrefixBit31,hn]
  have hz (l : List V) : (l.map (fun _ => (0:ℤ))).sum = 0 := by
    induction l <;> simp [*]
  change (∑ w, f w) = _
  rw [← ha,List.sum_toFinset _ hn,List.map_append,List.sum_append,hl,hr,hz,add_zero]

#print axioms cfActualListPrefix_split31
#print axioms cfActualRankPrefix_of_split31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
