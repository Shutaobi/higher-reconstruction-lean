import HigherReconstruction.HRFormsTower

/-! Finite-at-every-window Taylor summation of the maps of all
simplicial degrees. These are maps of completed degree-zero carriers;
preservation of the MC equation is a separate assertion. -/
noncomputable section
namespace HigherReconstruction.HRForms.Tower
open scoped TensorProduct
variable {k : Type} [Field k] {G : Tower k} {U V : Type}
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

def sumCuts (z : ℕ → G.Limit U) (hz : ∀ m j, m ≤ j → (z j).val m = 0) : G.Limit U :=
  ⟨fun m => ∑ j ∈ Finset.range m, (z j).val m,by
    intro a b h
    rw [map_sum]
    simp only [show ∀ j, (G.down a b h).rTensor U ((z j).val b) = (z j).val a from
      fun j => (z j).property a b h]
    symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro j _ hj
    exact hz a j (Nat.le_of_not_gt (fun t => hj (Finset.mem_range.mpr t)))⟩

theorem sumCuts_at (z : ℕ → G.Limit U) (hz : ∀ m j, m ≤ j → (z j).val m = 0) (m : ℕ) :
    (sumCuts z hz).val m = ∑ j ∈ Finset.range m, (z j).val m := rfl

theorem sumCuts_post (g : U →ₗ[k] V) (z : ℕ → G.Limit U) (w : ℕ → G.Limit V)
    (hz : ∀ m j, m ≤ j → (z j).val m = 0)
    (hw : ∀ m j, m ≤ j → (w j).val m = 0)
    (hs : ∀ j, changeForm G.G G.down g (z j) = w j) :
    changeForm G.G G.down g (sumCuts z hz) = sumCuts w hw := by
  apply Subtype.ext
  funext m
  rw [changeForm_at,sumCuts_at,sumCuts_at,map_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun y : G.Limit V => y.val m) (hs j)

#print axioms sumCuts_at
#print axioms sumCuts_post
end HigherReconstruction.HRForms.Tower

end
