import HigherReconstruction.OddRoofDRCollectBlocks
import HigherReconstruction.OddRoofPowerSigns

/-! Exact reindexing of all the positive ordered cuts and input permutations
when a finite Taylor component is deconcatenated after its l-th output. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
open Finset
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open scoped Classical
variable {n l r : ℕ}

structure Sides (n l r : ℕ) where
  a : ℕ
  b : ℕ
  total : a+b=n
  left : Cut a l
  right : Cut b r

def leftLength (c : Cut n (l+r)) : ℕ :=
  ∑ i : Fin l, sizes c (Fin.castAdd r i)

def rightLength (c : Cut n (l+r)) : ℕ :=
  ∑ i : Fin r, sizes c (Fin.natAdd l i)

theorem lengths (c : Cut n (l+r)) : leftLength c + rightLength c = n :=
  (Fin.sum_univ_add (sizes c)).symm.trans c.property.2

def split (c : Cut n (l+r)) : Sides n l r where
  a := leftLength c
  b := rightLength c
  total := lengths c
  left :=
    ⟨fun i => ⟨sizes c (Fin.castAdd r i), Nat.lt_succ_of_le
      (Finset.single_le_sum (f:=fun j : Fin l => sizes c (Fin.castAdd r j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩,fun i => sizes_pos c (Fin.castAdd r i),rfl⟩
  right :=
    ⟨fun i => ⟨sizes c (Fin.natAdd l i), Nat.lt_succ_of_le
      (Finset.single_le_sum (f:=fun j : Fin r => sizes c (Fin.natAdd l j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩,fun i => sizes_pos c (Fin.natAdd l i),rfl⟩

private def joinedSizes (s : Sides n l r) : Fin (l+r) → ℕ :=
  Fin.addCases (sizes s.left) (sizes s.right)

private theorem joined_bound (s : Sides n l r) (j : Fin (l+r)) : joinedSizes s j < n+1 := by
  induction j using Fin.addCases with
  | left i =>
    simp only [joinedSizes,Fin.addCases_left]
    have h := (s.left.val i).is_lt
    have e := s.total
    exact (show sizes s.left i < n+1 by dsimp [sizes] at *; omega)
  | right i =>
    simp only [joinedSizes,Fin.addCases_right]
    have h := (s.right.val i).is_lt
    have e := s.total
    exact (show sizes s.right i < n+1 by dsimp [sizes] at *; omega)

private theorem joined_pos (s : Sides n l r) (j : Fin (l+r)) : 0 < joinedSizes s j := by
  induction j using Fin.addCases with
  | left i => simpa only [joinedSizes,Fin.addCases_left] using sizes_pos s.left i
  | right i => simpa only [joinedSizes,Fin.addCases_right] using sizes_pos s.right i

def joinCut (s : Sides n l r) : Cut n (l+r) :=
  ⟨fun i => ⟨joinedSizes s i,joined_bound s i⟩,joined_pos s,by
    change (∑ i, joinedSizes s i) = n
    rw [Fin.sum_univ_add]
    simp only [joinedSizes,Fin.addCases_left,Fin.addCases_right]
    exact (congrArg₂ (·+·) s.left.property.2 s.right.property.2).trans s.total⟩

@[simp] theorem joined_left (s : Sides n l r) (i : Fin l) :
    sizes (joinCut s) (Fin.castAdd r i) = sizes s.left i := by
  simp [joinCut,sizes,joinedSizes]

@[simp] theorem joined_right (s : Sides n l r) (i : Fin r) :
    sizes (joinCut s) (Fin.natAdd l i) = sizes s.right i := by
  simp [joinCut,sizes,joinedSizes]

@[simp] theorem left_join (s : Sides n l r) : leftLength (joinCut s) = s.a := by
  simp only [leftLength,joined_left]
  exact s.left.property.2

@[simp] theorem right_join (s : Sides n l r) : rightLength (joinCut s) = s.b := by
  simp only [rightLength,joined_right]
  exact s.right.property.2

theorem join_split (c : Cut n (l+r)) : joinCut (split c) = c := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  induction i using Fin.addCases with
  | left j =>
      change sizes (joinCut (split c)) (Fin.castAdd r j) = _
      rw [joined_left]; rfl
  | right j =>
      change sizes (joinCut (split c)) (Fin.natAdd l j) = _
      rw [joined_right]; rfl

theorem join_injective : Function.Injective (joinCut (n:=n) (l:=l) (r:=r)) := by
  intro s t h
  have a : s.a = t.a := (left_join s).symm.trans ((congrArg leftLength h).trans (left_join t))
  have b : s.b = t.b := (right_join s).symm.trans ((congrArg rightLength h).trans (right_join t))
  cases s with
  | mk sa sb st sl sr =>
    cases t with
    | mk ta tb tt tl tr =>
      change sa = ta at a
      change sb = tb at b
      subst ta tb
      have hl : sl = tl := by
        apply Subtype.ext
        funext i
        apply Fin.ext
        simpa only [joined_left] using congrArg (fun c => sizes c (Fin.castAdd r i)) h
      have hr : sr = tr := by
        apply Subtype.ext
        funext i
        apply Fin.ext
        simpa only [joined_right] using congrArg (fun c => sizes c (Fin.natAdd l i)) h
      subst tl tr
      rfl

def cutFactor : Sides n l r ≃ Cut n (l+r) :=
  ⟨joinCut,split,fun s => join_injective (join_split (joinCut s)),join_split⟩

def permFactor (s : Sides n l r) :
    Slice.Pieces s.a s.b ≃ Equiv.Perm (Fin n) :=
  (Slice.factor s.a s.b).trans ((finCongr s.total).permCongr)

def jointFactor : (s : Sides n l r) × Slice.Pieces s.a s.b ≃
    Cut n (l+r) × Equiv.Perm (Fin n) :=
  (Equiv.sigmaCongr cutFactor permFactor).trans (Equiv.sigmaEquivProd _ _)

noncomputable instance : Fintype (Sides n l r) :=
  Fintype.ofEquiv _ (cutFactor (n:=n) (l:=l) (r:=r)).symm

theorem term_reindex {A : Type} [AddCommMonoid A] (f : Cut n (l+r) → Equiv.Perm (Fin n) → A) :
    (∑ c, ∑ π, f c π) = ∑ s : Sides n l r, ∑ t : Slice.Pieces s.a s.b,
      f (joinCut s) (permFactor s t) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp jointFactor]
  change (∑ i : Σ s : Sides n l r, Slice.Pieces s.a s.b, f (joinCut i.1) (permFactor i.1 i.2)) = _
  exact Fintype.sum_sigma' (fun (s : Sides n l r) (t : Slice.Pieces s.a s.b) => f (joinCut s) (permFactor s t))

theorem factorial_split (k : Type) [Field k] (s : Sides n l r) :
    internal k (joinCut s) = internal k s.left * internal k s.right := by
  unfold internal
  rw [Fin.prod_univ_add]
  simp only [joined_left,joined_right,mul_inv]

def fullDegree (s : Sides n l r) (d : Fin n → ℤ) : Fin (s.a+s.b) → ℤ :=
  d ∘ finCongr s.total

theorem perm_exponent (s : Sides n l r) (d : Fin n → ℤ) (t : Slice.Pieces s.a s.b) :
    inversions d (permFactor s t) =
      inversions (fullDegree s d) (t.1.val * Slice.join t.2.1 t.2.2) := by
  rcases s with ⟨a,b,h,c₁,c₂⟩
  change a+b=n at h
  subst n
  rfl

theorem weight_deconcatenate (k : Type) [Field k] (s : Sides n l r)
    (d : Fin n → ℤ) (t : Slice.Pieces s.a s.b) :
    Weight.χ k (inversions d (permFactor s t)) * internal k (joinCut s) =
      Weight.χ k (inversions (fullDegree s d) t.1.val) *
        ((Weight.χ k (inversions (Slice.left (fullDegree s d ∘ t.1.val)) t.2.1) * internal k s.left) *
         (Weight.χ k (inversions (Slice.right (fullDegree s d ∘ t.1.val)) t.2.2) * internal k s.right)) := by
  rw [perm_exponent,sign_cocycle,Slice.join_inv,Weight.sign_sum,factorial_split]
  ring

#print axioms join_split
#print axioms jointFactor
#print axioms term_reindex
#print axioms factorial_split
#print axioms perm_exponent
#print axioms weight_deconcatenate
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
