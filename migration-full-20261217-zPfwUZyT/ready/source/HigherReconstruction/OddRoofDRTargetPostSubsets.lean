import HigherReconstruction.OddRoofDRTargetPostRead

/-! Reindex the bounded-width coproduct read by literal subsets of
the original source positions, with their original Koszul signs. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPost
open Finset DiscChart CutFactor
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym (Ordered Split extract inversions)
open Grid.Sym.Power.Slice (Cuts left right left_take right_drop)
open scoped TensorProduct Classical
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 110000

def castCuts (a b m : ℕ) (e : a+b=m) :
    Cuts a b ≃ {τ : Equiv.Perm (Fin m) // Ordered a τ} := by
  subst m
  exact Equiv.refl _

theorem cast_take {a b m : ℕ} (e : a+b=m) (τ : Cuts a b) {A : Type} (g : Fin m → A) :
    List.ofFn (fun i : Fin a => g (finCongr e (τ.val (Fin.castAdd b i)))) =
      (List.ofFn (g ∘ (castCuts a b m e τ).val)).take a := by
  subst m
  simpa only [castCuts,Equiv.refl_apply,finCongr_apply,Fin.cast_eq_self,left,Function.comp_apply] using
    left_take (a:=a) (b:=b) (g ∘ τ.val)

theorem cast_drop {a b m : ℕ} (e : a+b=m) (τ : Cuts a b) {A : Type} (g : Fin m → A) :
    List.ofFn (fun i : Fin b => g (finCongr e (τ.val (Fin.natAdd a i)))) =
      (List.ofFn (g ∘ (castCuts a b m e τ).val)).drop a := by
  subst m
  simpa only [castCuts,Equiv.refl_apply,finCongr_apply,Fin.cast_eq_self,right,Function.comp_apply] using
    right_drop (a:=a) (b:=b) (g ∘ τ.val)

theorem cast_inversions {a b m : ℕ} (e : a+b=m) (τ : Cuts a b) (d : Fin m → ℤ) :
    inversions (d ∘ finCongr e) τ.val = inversions d (castCuts a b m e τ).val := by
  subst m
  rfl

abbrev WidthSlots (n : ℕ) := Σ a : Fin (n+1), Cuts a.val (n-a.val)

def widthC (n : ℕ) (a : Fin (n+1)) :
    Cuts a.val (n-a.val) ≃ {τ : Equiv.Perm (Fin n) // Ordered a.val τ} :=
  castCuts a.val (n-a.val) n (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt))

def widthToSplit (n : ℕ) : WidthSlots n ≃ Split n where
  toFun q := ⟨(q.1,(widthC n q.1 q.2).val),(widthC n q.1 q.2).property⟩
  invFun q := ⟨q.val.1,(widthC n q.val.1).symm ⟨q.val.2,q.property⟩⟩
  left_inv q := by
    rcases q with ⟨a,τ⟩
    change (⟨a,(widthC n a).symm (widthC n a τ)⟩ : WidthSlots n) = ⟨a,τ⟩
    rw [Equiv.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨⟨a,τ⟩,h⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact congrArg Subtype.val ((widthC n a).apply_symm_apply ⟨τ,h⟩)

def subsetEquiv (n : ℕ) : WidthSlots n ≃ Finset (Fin n) :=
  (widthToSplit n).trans (Grid.Sym.splitting n).symm

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem subset_left (q : WidthSlots n) (g : Fin n → Letter k I) :
    List.ofFn (fun i => g (leftAt q.1 q.2 i)) = part g (subsetEquiv n q) := by
  let a := q.1
  let σ := widthC n a q.2
  let s := extract a.val σ.val
  have h := Grid.Sym.take_unshuffle g s
  rw [σ.property.card,σ.property.recover] at h
  exact (cast_take (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)) q.2 g).trans h

omit [Fintype I] [DecidableEq I] in
theorem subset_right (q : WidthSlots n) (g : Fin n → Letter k I) :
    List.ofFn (fun i => g (rightAt q.1 q.2 i)) = part g (subsetEquiv n q)ᶜ := by
  let a := q.1
  let σ := widthC n a q.2
  let s := extract a.val σ.val
  have h := Grid.Sym.drop_unshuffle g s
  rw [σ.property.card,σ.property.recover] at h
  exact (cast_drop (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)) q.2 g).trans h

omit [Fintype I] [DecidableEq I] in
theorem subset_sign (q : WidthSlots n) (g : Fin n → Letter k I) :
    shuffleSign k (fun i => (g i).1) q.1 q.2 = Shift.sign g (subsetEquiv n q) := by
  let a := q.1
  let σ := widthC n a q.2
  let s := extract a.val σ.val
  change Weight.χ k (inversions ((fun i => (g i).1) ∘
    finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt))) q.2.val) = Shift.sign g s
  rw [cast_inversions,Shift.sign,← Grid.Sym.inversion_split (fun i => (g i).1) s,σ.property.recover]
  rfl

variable [CharZero k]
theorem half_post (T : Series P W) (h : Swap T)
    (d r : Fin n → ℤ) (hr : ∀ i, 1 ≤ r i) (x : ∀ i, Piece k I W d r i) :
    (2:k)⁻¹ • pairRead (OrderedSplit.out P W 1 1
      (Mixed.assemble T r hr 2 (Mixed.pureInput r d x))) =
    (2:k)⁻¹ • ∑ s : Finset (Fin n), Shift.sign (fun i => (d i,(x i).val)) s •
      Shift.post T (part (fun i => (d i,(x i).val)) s) (part (fun i => (d i,(x i).val)) sᶜ) := by
  rw [half_split T h d r hr x]
  apply congrArg ((2:k)⁻¹ • ·)
  rw [← Fintype.sum_sigma']
  apply Fintype.sum_equiv (subsetEquiv n)
  intro q
  let g := fun i => (d i,(x i).val)
  change shuffleSign k d q.1 q.2 •
      Shift.post T (List.ofFn (fun i => g (leftAt q.1 q.2 i)))
        (List.ofFn (fun i => g (rightAt q.1 q.2 i))) =
    Shift.sign g (subsetEquiv n q) • Shift.post T (part g (subsetEquiv n q)) (part g (subsetEquiv n q)ᶜ)
  rw [subset_left,subset_right,← subset_sign q g]

#print axioms cast_inversions
#print axioms subset_left
#print axioms subset_right
#print axioms subset_sign
#print axioms half_post
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPost

