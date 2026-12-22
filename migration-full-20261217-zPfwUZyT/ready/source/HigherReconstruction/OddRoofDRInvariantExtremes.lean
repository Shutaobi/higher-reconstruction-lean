import HigherReconstruction.OddRoofDRInvariantCut

/-! Fixedness can be read from the two extreme interior cuts. This
uses actual signed actions and the actual ordered tensor split. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.InvariantCut
open Finset DiscChart TargetAction
open Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 140000

variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] {a b m n : ℕ}
local notation "T" => Tensor (k:=k) G
local notation "J" => fixed (k:=k) G

def BlockFixed (z : T a ⊗[k] T b) : Prop :=
  ∀ (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)),
    TensorProduct.map (act G π) (act G σ) z = z

theorem block_of_image (z : J a ⊗[k] J b) :
    BlockFixed G (TensorProduct.map (J a).subtype (J b).subtype z) := by
  intro π σ
  have h {r : ℕ} (ρ : Equiv.Perm (Fin r)) :
      (act G ρ).comp (J r).subtype = (J r).subtype := by
    apply LinearMap.ext
    intro x
    exact (Action.stable_iff (signed G r) x.val).mp x.property ρ
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp,h,h]

def relocate (e : m=n) : T m ≃ₗ[k] T n :=
  PiTensorProduct.reindex k (fun _ : Fin m => Graded G) (finCongr e)

theorem relocate_refl (z : T m) : relocate G (rfl : m=m) z = z := by
  unfold relocate
  rw [show finCongr (rfl : m=m) = Equiv.refl (Fin m) from rfl,PiTensorProduct.reindex_refl]
  rfl

theorem relocate_act (e : m=n) (π : Equiv.Perm (Fin m)) (z : T m) :
    relocate G e (act G π z) = act G ((finCongr e).permCongr π) (relocate G e z) := by
  subst n
  rw [relocate_refl,relocate_refl]
  rfl

theorem relocate_fixed (e : m=n) (z : T m) (hz : z ∈ J m) :
    relocate G e z ∈ J n := by
  subst n
  rwa [relocate_refl]

theorem fixed_adjacent (z : T m)
    (h : ∀ (i j : Fin m), j.val=i.val+1 → act G (Equiv.swap i j) z = z) : z ∈ J m := by
  rw [Action.stable_iff]
  intro π
  change act G π z = z
  induction π using adjacent_induction with
  | base => rw [act_one,LinearMap.id_apply]
  | step ρ i j hi ih =>
    rw [act_mul,LinearMap.comp_apply,h i j hi] at ih
    exact ih

theorem join_swap_left (i j : Fin a) :
    join (Equiv.swap i j) (1 : Equiv.Perm (Fin b)) =
      Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j) := by
  change finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (Equiv.swap i j) (Equiv.refl (Fin b))) = _
  rw [Equiv.Perm.sumCongr_swap_refl]
  exact Equiv.symm_trans_swap_trans (Sum.inl i) (Sum.inl j) finSumFinEquiv

theorem join_swap_right (i j : Fin b) :
    join (1 : Equiv.Perm (Fin a)) (Equiv.swap i j) =
      Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j) := by
  change finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (Equiv.refl (Fin a)) (Equiv.swap i j)) = _
  rw [Equiv.Perm.sumCongr_refl_swap]
  exact Equiv.symm_trans_swap_trans (Sum.inr i) (Sum.inr j) finSumFinEquiv

theorem fixed_extremes (d : ℕ) (z : T (d+3))
    (hL : BlockFixed G (OrbitSplit.split G (d+2) 1 z))
    (hR : BlockFixed G (OrbitSplit.split G 1 (d+2) (relocate G (by omega) z))) :
    z ∈ J (d+3) := by
  apply fixed_adjacent G z
  intro i j h
  by_cases hj : j.val < d+2
  · let i' : Fin (d+2) := ⟨i.val,by omega⟩
    let j' : Fin (d+2) := ⟨j.val,hj⟩
    have ei : Fin.castAdd 1 i' = i := Fin.ext rfl
    have ej : Fin.castAdd 1 j' = j := Fin.ext rfl
    apply (OrbitSplit.split G (d+2) 1).injective
    rw [← ei,← ej,← join_swap_left,split_join]
    exact hL _ _
  · let e : d+3 = 1+(d+2) := by omega
    have hi0 : 1 ≤ i.val := by omega
    let i' : Fin (d+2) := ⟨i.val-1,by have := i.isLt; omega⟩
    let j' : Fin (d+2) := ⟨j.val-1,by have := j.isLt; omega⟩
    have ei : finCongr e i = Fin.natAdd 1 i' :=
      Fin.ext (by change i.val = 1+(i.val-1); omega)
    have ej : finCongr e j = Fin.natAdd 1 j' :=
      Fin.ext (by change j.val = 1+(j.val-1); omega)
    apply (relocate G e).injective
    rw [relocate_act]
    have es : (finCongr e).permCongr (Equiv.swap i j) =
        Equiv.swap (finCongr e i) (finCongr e j) :=
      Equiv.symm_trans_swap_trans i j (finCongr e)
    apply (OrbitSplit.split G 1 (d+2)).injective
    rw [es,ei,ej,← join_swap_right,split_join]
    exact hR _ _

#print axioms block_of_image
#print axioms relocate_fixed
#print axioms fixed_extremes
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.InvariantCut

