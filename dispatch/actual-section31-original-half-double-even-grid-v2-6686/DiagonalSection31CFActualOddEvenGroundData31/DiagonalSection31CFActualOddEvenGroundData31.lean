import HigherReconstruction.HHBarUnfoldCliff

/-! On the native even subalgebra of the odd Laurent algebra, reading
half powers recovers the same input letters and exponents. The ordered
ground array is not re-enumerated. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open scoped BigOperators
variable {k : Type*} {S : Type*} [Field k] [CharZero k]

theorem printedCFOddEvenGroundData31 (w : List (S × ℤ)) :
    let v := twiceInput w
    let e : Fin v.length → ℤ := fun i => (v.get i).2 / 2
    List.ofFn (fun i => ((v.get i).1,e i)) = w ∧
      charge true v = 2*(∑ i,e i) ∧
      (fun i : Fin v.length => ((v.get i).2:k)/2) = (fun i => (e i:k)) := by
  intro v e
  have hslot (i : Fin v.length) : (v.get i).2 = 2*e i := by
    have hm : v.get i ∈ v := List.get_mem v i
    change v.get i ∈ w.map (fun x => (x.1,2*x.2)) at hm
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
    have ht := congrArg (Prod.snd : S × ℤ → ℤ) hx
    change 2*x.2 = (v.get i).2 at ht
    change (v.get i).2 = 2*((v.get i).2/2)
    rw [← ht]
    omega
  refine ⟨?_,?_,?_⟩
  · have hm : List.ofFn (fun i => ((v.get i).1,e i)) =
        v.map (fun z => (z.1,z.2/2)) := by
      change List.ofFn (fun i => ((v.get i).1,(v.get i).2/2)) = _
      simpa only [List.map_ofFn,Function.comp_def] using
        congrArg (fun u : List (S × ℤ) => u.map (fun z => (z.1,z.2/2))) (List.ofFn_get v)
    rw [hm]
    have he (x : S × ℤ) : (x.1,(2*x.2)/2) = x := by
      apply Prod.ext
      · rfl
      · change (2*x.2)/2=x.2
        omega
    change (twiceInput w).map (fun z => (z.1,z.2/2)) = w
    simp only [twiceInput,List.map_map,Function.comp_def,he]
    have hid (xs : List (S × ℤ)) : xs.map (fun x => x) = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,ih]
    exact hid w
  · have hs : (v.map Prod.snd).sum = ∑ i,(v.get i).2 := by
      simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using
        congrArg (fun u : List (S × ℤ) => (u.map Prod.snd).sum) (List.ofFn_get v).symm
    simp only [charge,step,one_mul,hs,hslot,Finset.mul_sum]
  · funext i
    apply (div_eq_iff (by norm_num : (2:k) ≠ 0)).2
    rw [hslot i,Int.cast_mul,show ((2:ℤ):k) = 2 by norm_num]
    exact mul_comm _ _

#print axioms printedCFOddEvenGroundData31
end HigherReconstruction.Characteristic.Unfold
