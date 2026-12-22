
import HigherReconstruction.GZJetQuotientBase
noncomputable section
namespace HigherReconstruction.PCDual.GZ.JetQuotient
open PCTensor Topology
open scoped Classical
universe u
variable {k S : Type u} [Field k] (length : S → ℕ) (L : Submodule k (S → k))

theorem rep_step {n : ℕ} (a : Jet length k n) (y : Stage length L (n+1))
    (h : stageMap length L (Nat.le_succ n) y = (L.map (cut length n)).mkQ a) :
    ∃ b : Jet length k (n+1), (L.map (cut length (n+1))).mkQ b = y ∧
      down length (Nat.le_succ n) b = a := by
  obtain ⟨b,rfl⟩ := (L.map (cut length (n+1))).mkQ_surjective y
  rw [stageMap_class] at h
  have hy : down length (Nat.le_succ n) b - a ∈ L.map (cut length n) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (L.map (cut length n)).mkQ (down length (Nat.le_succ n) b - a) = 0
    rw [map_sub,h,sub_self]
  obtain ⟨f,hf,hq⟩ := hy
  refine ⟨b-cut length (n+1) f,?_,?_⟩
  · rw [map_sub,show (L.map (cut length (n+1))).mkQ (cut length (n+1) f) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨f,hf,rfl⟩,sub_zero]
  · rw [map_sub,down_cut,hq,sub_sub_cancel]

def rep (y : Limit length L) (n : ℕ) :
    {x : Jet length k n // (L.map (cut length n)).mkQ x = y.val n} :=
  match n with
  | 0 =>
    ⟨Classical.choose ((L.map (cut length 0)).mkQ_surjective (y.val 0)),
      Classical.choose_spec ((L.map (cut length 0)).mkQ_surjective (y.val 0))⟩
  | n+1 =>
    let p := rep y n
    let H := rep_step length L p.val (y.val (n+1)) ((y.property n).trans p.property.symm)
    ⟨Classical.choose H,(Classical.choose_spec H).1⟩

theorem rep_down (y : Limit length L) (n : ℕ) :
    down length (Nat.le_succ n) (rep length L y (n+1)).val = (rep length L y n).val :=
  (Classical.choose_spec (rep_step length L (rep length L y n).val (y.val (n+1))
    ((y.property n).trans (rep length L y n).property.symm))).2

theorem rep_cut (y : Limit length L) {m n : ℕ} (h : m ≤ n) :
    down length h (rep length L y n).val = (rep length L y m).val := by
  induction h with
  | refl => rfl
  | @step n h ih =>
    have e := congrArg (down (k:=k) length h) (rep_down length L y n)
    exact e.trans ih

def representative (y : Limit length L) : S → k := fun s => (rep length L y (length s)).val ⟨s,le_rfl⟩

theorem representative_cut (y : Limit length L) (n : ℕ) :
    cut length n (representative length L y) = (rep length L y n).val := by
  funext s
  exact (congrFun (rep_cut length L y s.property) ⟨s.val,le_rfl⟩).symm

theorem representative_class (y : Limit length L) :
    compare length L (L.mkQ (representative length L y)) = y := by
  apply Subtype.ext
  funext n
  change (L.map (cut length n)).mkQ (cut length n (representative length L y)) = y.val n
  rw [representative_cut]
  exact (rep length L y n).property

theorem compare_surj : Function.Surjective (compare length L) :=
  fun y => ⟨_,representative_class length L y⟩

#print axioms rep_step
#print axioms compare_surj
end HigherReconstruction.PCDual.GZ.JetQuotient

