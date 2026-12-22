import HigherReconstruction.KBSigned

/-! Direct sums of shifted Hom complexes, on their literal total spaces. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

variable {S T : Type u} [AddCommGroup S] [AddCommGroup T] [Module k S] [Module k T]
    {p : ℤ → Submodule k S} {q : ℤ → Submodule k T}

def δ (k : Type u) [Field k] (i j : ℤ) : k := if i=j then 1 else 0

theorem apart (p : ℤ → Submodule k S) (f : ℤ → Module.End k S)
    (reads : ∀ i j x, x ∈ p j → f i x = δ k i j • x)
    (h : ∀ x : S, x ∈ ⨆ i, p i) : DirectSum.IsInternal p := by
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top p).mpr
  refine ⟨?_,top_unique (fun x _ => h x)⟩
  intro i
  apply Submodule.disjoint_def.mpr
  intro x hx hz
  have le : (⨆ j, ⨆ (_ : j ≠ i), p j) ≤ LinearMap.ker (f i) := by
    refine iSup_le fun j => iSup_le fun hn => ?_
    intro y hy
    rw [LinearMap.mem_ker,reads i j y hy,δ,if_neg (Ne.symm hn),zero_smul]
  have e : f i x = 0 := le hz
  rwa [reads i i x hx,δ,if_pos rfl,one_smul] at e

theorem shift_direct (h : DirectSum.IsInternal p) :
    DirectSum.IsInternal (fun i => p (i-1)) := by
  refine apart _ (fun i => diagonal h (δ k (i-1))) ?_ ?_
  · intro i j x hx
    rw [diagonal_at h _ (i:=j-1) hx]
    simp only [δ,sub_left_inj]
  · intro x
    let L := ⨆ i : ℤ, p (i-1)
    refine all_weights (p:=p) x (fun y => y ∈ L)
      ?_ L.zero_mem (fun _ _ => L.add_mem) h
    intro i y hy
    exact (le_iSup (fun j : ℤ => p (j-1)) (i+1)) (by simpa only [add_sub_cancel_right] using hy)

theorem product_direct (h : DirectSum.IsInternal p) (g : DirectSum.IsInternal q) :
    DirectSum.IsInternal (fun i => (p i).prod (q i)) := by
  refine apart _ (fun i => (diagonal h (δ k i)).prodMap (diagonal g (δ k i))) ?_ ?_
  · intro i j x hx
    exact Prod.ext (diagonal_at h _ (i:=j) hx.1) (diagonal_at g _ (i:=j) hx.2)
  · rintro ⟨x,y⟩
    let L := ⨆ i : ℤ, (p i).prod (q i)
    have a : (x, (0:T)) ∈ L := by
      refine all_weights (p:=p) x (fun t => (t,(0:T)) ∈ L) ?_ L.zero_mem ?_ h
      · intro i a ha
        exact (le_iSup (fun i => (p i).prod (q i)) i) ⟨ha,(q i).zero_mem⟩
      · intro a b ha hb
        simpa only [Prod.mk_add_mk,zero_add] using L.add_mem ha hb
    have b : ((0:S),y) ∈ L := by
      refine all_weights (p:=q) y (fun t => ((0:S),t) ∈ L) ?_ L.zero_mem ?_ g
      · intro i b hb
        exact (le_iSup (fun i => (p i).prod (q i)) i) ⟨(p i).zero_mem,hb⟩
      · intro a b ha hb
        simpa only [Prod.mk_add_mk,zero_add] using L.add_mem ha hb
    simpa only [Prod.mk_add_mk,zero_add,add_zero] using L.add_mem a b

#print axioms shift_direct
#print axioms product_direct
end HigherReconstruction.Periodic.Cat.DG.Interval
