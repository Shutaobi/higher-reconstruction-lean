import HigherReconstruction.HRMarkedCFActualRankInversionBilinear31

/-! A real derivative targeting one literal vertex changes the total
body degree of its block exactly once. Nondeduplication is enforced
by the actual block's Nodup. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped Classical

theorem cfActualListSingleDebit31 {V : Type} (d : V → ℤ)
    (l : List V) (hn : l.Nodup) (a : V) (q : ℤ) :
    (l.map (cfActualRankDebit31 d a q)).sum = (l.map d).sum - if a∈l then q else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hh,hN⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.sum_cons,ih hN,cfActualRankDebit31,List.mem_cons]
    by_cases e : v=a
    · subst v
      simp only [if_true,hh,if_false,sub_zero,true_or]
      ring
    · have e' : a≠v := Ne.symm e
      simp only [e,e',if_false,false_or,sub_zero]
      ring

#print axioms cfActualListSingleDebit31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
