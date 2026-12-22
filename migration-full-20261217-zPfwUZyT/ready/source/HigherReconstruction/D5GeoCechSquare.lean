import HigherReconstruction.D5GeoCechRestrictions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {B : Type u} [CommRing B] {m : ℕ}
variable {E : Finset (Fin m) → Type u} [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]

abbrev Pairs (s : Finset (Fin m)) := Σ i : Face s, Face (s.erase i.val)

def flip (s : Finset (Fin m)) (p : Pairs s) : Pairs s :=
  ⟨⟨p.2.val, (Finset.mem_erase.mp p.2.property).2⟩,
    ⟨p.1.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp p.2.property).1.symm,p.1.property⟩⟩⟩

def flipEquiv (s : Finset (Fin m)) : Pairs s ≃ Pairs s where
  toFun := flip s
  invFun := flip s
  left_inv := by rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; rfl
  right_inv := by rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; rfl

def weight (s : Finset (Fin m)) (p : Pairs s) : ℤ :=
  sign s p.1.val * sign (s.erase p.1.val) p.2.val

private theorem erase_rank (s : Finset (Fin m)) (i j : Fin m) (hi : i ∈ s) :
    ((s.erase i).filter (fun x => x < j)).card =
      (s.filter (fun x => x < j)).card - if i < j then 1 else 0 := by
  rw [Finset.filter_erase]
  by_cases h : i < j
  · rw [if_pos h, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi,h⟩)]
  · rw [if_neg h, Nat.sub_zero, Finset.erase_eq_of_notMem (s := s.filter (fun x => x < j)) (a := i)
      (fun e => h (Finset.mem_filter.mp e).2)]

theorem flip_weight (s : Finset (Fin m)) (p : Pairs s) :
    weight s (flip s p) = - weight s p := by
  rcases p with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
  change sign s j * sign (s.erase j) i = - (sign s i * sign (s.erase i) j)
  unfold sign
  rw [erase_rank s i j hi, erase_rank s j i hjs]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [if_pos h, if_neg (not_lt.mpr h.le), Nat.sub_zero]
    have pos : 0 < (s.filter (fun x => x < i)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjs,h⟩⟩
    have e : (-1 : ℤ) ^ (s.filter (fun x => x < i)).card =
        -((-1 : ℤ) ^ ((s.filter (fun x => x < i)).card - 1)) := by
      conv_lhs => rw [show (s.filter (fun x => x < i)).card =
        (s.filter (fun x => x < i)).card - 1 + 1 by omega]
      rw [pow_succ]
      ring
    rw [e]
    ring
  · simp only [if_pos h, if_neg (not_lt.mpr h.le), Nat.sub_zero]
    have pos : 0 < (s.filter (fun x => x < j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩
    have e : (-1 : ℤ) ^ (s.filter (fun x => x < j)).card =
        -((-1 : ℤ) ^ ((s.filter (fun x => x < j)).card - 1)) := by
      conv_lhs => rw [show (s.filter (fun x => x < j)).card =
        (s.filter (fun x => x < j)).card - 1 + 1 by omega]
      rw [pow_succ]
      ring
    rw [e]
    ring

structure StrictRestrictions where
  restrict : ∀ {s t : Finset (Fin m)}, s ⊆ t → E s →ₗ[B] E t
  trans : ∀ {s t v : Finset (Fin m)} (h : s ⊆ t) (j : t ⊆ v) (x : E s),
     restrict j (restrict h x) = restrict (h.trans j) x

def StrictRestrictions.edges (R : StrictRestrictions (B:=B) (E:=E)) : Restrictions (B:=B) E :=
  fun s i => R.restrict (Finset.erase_subset i.val s)

private def double {n : ℕ} (s : Intersection m (n+2)) (p : Pairs s.val) :
    Intersection m n := face (face s p.1) p.2
private theorem double_flip {n : ℕ} (s : Intersection m (n+2)) (p : Pairs s.val) :
    double s (flip s.val p) = double s p := by
  apply Subtype.ext
  ext y
  change y ∈ (s.val.erase p.2.val).erase p.1.val ↔ y ∈ (s.val.erase p.1.val).erase p.2.val
  simp only [Finset.mem_erase]
  tauto

private def evalAt (R : StrictRestrictions (B:=B) (E:=E)) {n : ℕ}
    (s : Finset (Fin m)) (x : Slots E n) (t : Intersection m n) (ht : t.val ⊆ s) : E s :=
  R.restrict ht (x t)

private theorem evalAt_eq (R : StrictRestrictions (B:=B) (E:=E)) {n : ℕ}
    (s : Finset (Fin m)) (x : Slots E n) (t t' : Intersection m n)
    (h : t = t') (ht : t.val ⊆ s) (ht' : t'.val ⊆ s) :
    evalAt R s x t ht = evalAt R s x t' ht' := by subst t'; rfl

theorem StrictRestrictions.delta_square (R : StrictRestrictions (B:=B) (E:=E)) (n : ℕ) :
    (delta R.edges (n+1)).comp (delta R.edges n) = 0 := by
  apply LinearMap.ext
  intro x
  funext s
  let f : Pairs s.val → E s.val := fun p =>
    weight s.val p • evalAt R s.val x (double s p)
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hf (p : Pairs s.val) : f (flip s.val p) = -f p := by
    unfold f
    rw [flip_weight, neg_smul, evalAt_eq R s.val x _ _ (double_flip s p)]
  change delta R.edges (n+1) (delta R.edges n x) s = 0
  simp only [delta_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul,
    StrictRestrictions.edges]
  have H : (∑ i : Face s.val, ∑ j : Face (s.val.erase i.val),
      weight s.val ⟨i,j⟩ •
        R.restrict (Finset.erase_subset i.val s.val)
          (R.restrict (Finset.erase_subset j.val (s.val.erase i.val))
            (x (double s ⟨i,j⟩)))) =
      (∑ i : Face s.val, ∑ j : Face (s.val.erase i.val), f ⟨i,j⟩) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    unfold f evalAt
    rw [R.trans]
    rfl
  change (∑ i : Face s.val, ∑ j : Face (s.val.erase i.val),
      weight s.val ⟨i,j⟩ •
        R.restrict (Finset.erase_subset i.val s.val)
          (R.restrict (Finset.erase_subset j.val (s.val.erase i.val))
            (x (double s ⟨i,j⟩)))) = 0
  rw [H]
  rw [← Fintype.sum_sigma]
  classical
  exact Finset.sum_involution (fun p _ => flip s.val p) (fun p hp => by rw [hf, add_neg_cancel]) (fun p hp hn => by
    intro e
    exact (Finset.mem_erase.mp p.2.property).1 (congrArg (fun z : Pairs s.val => z.1.val) e))
    (fun p hp => Finset.mem_univ _) (fun p hp => (flipEquiv s.val).left_inv p)

section Frame
variable {F : Finset (Fin m) → Type u} [∀ s, AddCommGroup (F s)] [∀ s, Module B (F s)]

def StrictRestrictions.reframe (R : StrictRestrictions (B:=B) (E:=E))
    (e : ∀ s, E s ≃ₗ[B] F s) : StrictRestrictions (B:=B) (E:=F) where
  restrict := fun {s t} h => (e t).toLinearMap.comp ((R.restrict h).comp (e s).symm.toLinearMap)
  trans := by
    intro s t v h j x
    change e v (R.restrict j ((e t).symm (e t (R.restrict h ((e s).symm x))))) =
      e v (R.restrict (h.trans j) ((e s).symm x))
    rw [LinearEquiv.symm_apply_apply, R.trans]

#print axioms StrictRestrictions.reframe
end Frame

#print axioms flip_weight
#print axioms StrictRestrictions.delta_square

end HigherReconstruction.D5Contact.Formal.Geometry.Cech
