import HigherReconstruction.OddRoofDRSourceInsertion
import HigherReconstruction.OddRoofPowerPrefix

/-! Corestriction of the actual source contraction. The Taylor read is
precisely the pre-bracket subset sum in the shifted equation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open DiscChart Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped DirectSum TensorProduct Classical
open Grid.Sym (extract take_unshuffle drop_unshuffle)
open Grid.Sym.Power.Slice (Cuts left_take right_drop)
open Collector
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {W n : ℕ}
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 120000

local notation "B" => G (k:=k) (I:=I) (W:=W)
local notation "D" => Fin (2+n) → ℤ

def letters (d : D) (x : ∀ i, B 1 (d i)) : Fin (2+n) → Letter k I :=
  fun i => (d i,(x i).val)

def fstPos (τ : Cuts 2 n) : Fin (2+n) := τ.val (Fin.castAdd n 0)
def sndPos (τ : Cuts 2 n) : Fin (2+n) := τ.val (Fin.castAdd n 1)
def restPos (τ : Cuts 2 n) (i : Fin n) : Fin (2+n) := τ.val (Fin.natAdd 2 i)

def packed (o : Weight.Labels I) (τ : Cuts 2 n)
    (d : D) (x : ∀ i, B 1 (d i)) : Fin (1+n) → Σ p : ℤ, B 1 p :=
  Fin.append (fun _ : Fin 1 => ⟨d (fstPos τ)+d (sndPos τ)+1,
    Submodule.inclusion (Weight.space_mono (show (1:ℤ) ≤ 2 by omega))
      (onGrade o 1 1 _ _ (x (fstPos τ)) (x (sndPos τ)))⟩)
    (fun i => ⟨d (restPos τ i),x (restPos τ i)⟩)

theorem packed_pure (o : Weight.Labels I) (τ : Cuts 2 n) (d : D) (x : ∀ i, B 1 (d i)) :
    Mixed.pureInput (fun _ : Fin (1+n) => 1) (fun i => (packed o τ d x i).1)
        (fun i => (packed o τ d x i).2) =
      PiTensorProduct.tprod k
        (Fin.append (fun _ : Fin 1 => weaken 2 1 (by omega) (piece o τ d x))
          (fun i => Mixed.includeGrade 1 (d (τ.val (Fin.natAdd 2 i))) (x (τ.val (Fin.natAdd 2 i))))) := by
  rw [Mixed.pureInput]
  apply congrArg (PiTensorProduct.tprod k)
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro a
    change (fun y : Σ p : ℤ, B 1 p => Mixed.includeGrade 1 y.1 y.2)
      (packed o τ d x (Fin.castAdd n a)) = _
    rw [packed,Fin.append_left,Fin.append_left,piece,weaken_at]
    rfl
  · intro b
    change (fun y : Σ p : ℤ, B 1 p => Mixed.includeGrade 1 y.1 y.2)
      (packed o τ d x (Fin.natAdd 1 b)) = _
    rw [packed,Fin.append_right,Fin.append_right]
    rfl

omit [Fintype I] [DecidableEq I] in
theorem part_take (g : Fin (2+n) → Letter k I) (τ : Cuts 2 n) :
    part g (extract 2 τ.val) = [g (fstPos τ),g (sndPos τ)] := by
  have e := take_unshuffle g (extract 2 τ.val)
  rw [τ.property.card,τ.property.recover,← left_take] at e
  change List.ofFn (Grid.Sym.Power.Slice.left (g ∘ τ.val)) =
    part g (extract 2 τ.val) at e
  rw [← e]
  simp only [Grid.Sym.Power.Slice.left,Function.comp_apply,List.ofFn_succ,List.ofFn_zero]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem part_drop (g : Fin (2+n) → Letter k I) (τ : Cuts 2 n) :
    part g (extract 2 τ.val)ᶜ = List.ofFn (fun i => g (restPos τ i)) := by
  have e := drop_unshuffle g (extract 2 τ.val)
  rw [τ.property.card,τ.property.recover,← right_drop] at e
  exact e.symm

theorem packed_words (o : Weight.Labels I) (τ : Cuts 2 n) (d : D) (x : ∀ i, B 1 (d i)) :
    Homogeneous.words (fun i => (packed o τ d x i).1) (fun _ => 1) (fun i => (packed o τ d x i).2) =
      Shift.binary o (letters d x (fstPos τ)) (letters d x (sndPos τ)) ::
        part (letters d x) (extract 2 τ.val)ᶜ := by
  rw [Homogeneous.words,part_drop]
  let b := Shift.binary o (letters d x (fstPos τ)) (letters d x (sndPos τ))
  let t := fun i => letters d x (restPos τ i)
  have e : (fun i => ((packed o τ d x i).1,(packed o τ d x i).2.val)) =
      Grid.Sym.Power.Slice.prepend b t := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [packed,Grid.Sym.Power.Slice.prepend,Fin.append_left,Fin.append_left]
      rfl
    · intro a
      rw [packed,Grid.Sym.Power.Slice.prepend,Fin.append_right,Fin.append_right]
      rfl
  rw [e]
  exact Grid.Sym.Power.Slice.prefix_list b t

variable {P : Palette k I}

theorem choose_read (T : Series P W) (o : Weight.Labels I) (τ : Cuts 2 n)
    (d : D) (x : ∀ i, B 1 (d i)) :
    Mixed.totalTaylor T (fun _ : Fin (1+n) => 1) (fun _ => le_rfl)
        (choosePair o τ (TargetAction.pure (B 1) d x)) =
      Shift.sign (letters d x) (extract 2 τ.val) •
        Shift.pre T o (part (letters d x) (extract 2 τ.val)) (part (letters d x) (extract 2 τ.val)ᶜ) := by
  rw [choosePair_at,map_smul,← packed_pure,Mixed.totalTaylor_at,packed_words]
  rw [pair_sign (k:=k) (I:=I) (W:=W) τ d x,part_take (letters d x) τ]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem part_len (g : Fin n → Letter k I) (s : Finset (Fin n)) :
    (part g s).length = s.card :=
  (List.length_map g).trans (Grid.Sym.order_length s)

theorem pre_other (T : Series P W) (o : Weight.Labels I) {u v : Word k I}
    (h : u.length ≠ 2) : Shift.pre T o u v = 0 := by
  rcases u with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp_all [Shift.pre]

theorem Q₂_pre (T : Series P W) (o : Weight.Labels I) (d : D) (x : ∀ i, B 1 (d i)) :
    ((Mixed.totalTaylor T (fun _ : Fin (1+n) => 1) (fun _ => le_rfl)).comp (Q₂ o n))
      (TargetAction.pure (B 1) d x) =
        ∑ s : Finset (Fin (2+n)), Shift.sign (letters d x) s •
          Shift.pre T o (part (letters d x) s) (part (letters d x) sᶜ) := by
  let g := letters d x
  let f := fun s : Finset (Fin (2+n)) => Shift.sign g s • Shift.pre T o (part g s) (part g sᶜ)
  rw [LinearMap.comp_apply,Q₂,LinearMap.sum_apply,map_sum]
  calc
    _ = ∑ τ : Cuts 2 n, f (pairIndex n τ).val := by
      apply sum_congr rfl
      intro τ _
      exact choose_read T o τ d x
    _ = ∑ s : {s : Finset (Fin (2+n)) // s.card = 2}, f s.val :=
      Fintype.sum_equiv (pairIndex n) _ _ (fun _ => rfl)
    _ = ∑ s : Finset (Fin (2+n)), f s := by
      have e := Finset.sum_subtype_eq_sum_filter (s:=(univ : Finset (Finset (Fin (2+n)))))
        f (p:=fun s : Finset (Fin (2+n)) => s.card=2)
      rw [Finset.subtype_univ] at e
      rw [e]
      apply sum_subset (filter_subset _ _)
      intro s _ hs
      have hn : s.card ≠ 2 := fun eq => hs (mem_filter.mpr ⟨mem_univ _,eq⟩)
      rw [show f s = Shift.sign g s • Shift.pre T o (part g s) (part g sᶜ) from rfl,
        pre_other T o (by rwa [part_len]),smul_zero]

#print axioms packed_pure
#print axioms part_take
#print axioms part_drop
#print axioms packed_words
#print axioms choose_read
#print axioms Q₂_pre
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair

