import HigherReconstruction.XZReverseChain

/-!
# Homogeneous support in the suspended bar

Gr is a concrete finite linear-combination predicate, retaining a
single total degree across each term.  In particular normalization
does not introduce any accidental identification of graded pieces.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k] {α : Type*}

inductive Gr (f : α → ℤ) (i : ℤ) : (α →₀ k) → Prop where
  | zero : Gr f i 0
  | basis (a : α) (ha : f a = i) : Gr f i (single a 1)
  | add {x y} : Gr f i x → Gr f i y → Gr f i (x+y)
  | smul (r : k) {x} : Gr f i x → Gr f i (r • x)

theorem Gr.sub {f : α → ℤ} {i : ℤ} {x y : α →₀ k} (hx : Gr f i x) (hy : Gr f i y) :
    Gr f i (x-y) := by simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))

def outerDeg (v : ℤ × List ℤ × ℤ) := v.1 + (deg v.2.1 + v.2.2)
def elem (a : ℤ) (w : List ℤ) (b : ℤ) : Outer k := single (a,w,b) 1

theorem gr_pref {i : ℤ} {v : BW k} (a : ℤ) (hv : Gr deg i v) :
    Gr deg (a-1+i) (pref a v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis w h =>
    change Gr _ _ (pref a (atom w))
    rw [pref_atom]
    exact .basis _ (by rw [deg_head,h])

theorem gr_inner {i : ℤ} {v : BW k} (hv : Gr deg i v) :
    Gr outerDeg i (inner v) := by
  induction hv with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | smul c _ h => rw [map_smul]; exact .smul c h
  | basis w h =>
    have hh : inner (single w (1 : k)) = elem 0 w 0 := Finsupp.mapDomain_single
    rw [hh]; exact .basis _ (by simp [outerDeg,h])

theorem gr_inside (w : List ℤ) : Gr deg (deg w + 1) (inside (k := k) w) := by
  induction w with
  | nil => exact .zero
  | cons a w ih =>
    cases w with
    | nil => exact .zero
    | cons b w =>
      rw [inside]
      apply Gr.smul; apply Gr.add
      · unfold merge; split
        · exact .zero
        · exact .smul _ (.basis _ (by simp only [deg_head]; omega))
      · rw [deg_head,add_assoc]
        exact gr_pref a ih

theorem gr_first (w : List ℤ) : Gr outerDeg (deg w + 1) (first (k := k) w) := by
  cases w with
  | nil => exact .zero
  | cons a w =>
    have hh : first (k := k) (a::w) = elem a w 0 := Finsupp.mapDomain_single
    rw [hh]
    exact .basis _ (by simp [outerDeg,deg_head];omega)

theorem gr_last (w : List ℤ) : Gr outerDeg (deg w + 1) (last (k := k) w) := by
  induction w using List.reverseRecOn with
  | nil => exact .zero
  | append_singleton w a =>
    have hh : right a (atom (k := k) w) = elem 0 w a := Finsupp.mapDomain_single
    rw [last_apply,hh]
    exact .smul _ (.basis _ (by simp [outerDeg,deg];omega))

theorem gr_dBar (w : List ℤ) : Gr outerDeg (deg w + 1) (dBar (atom (k := k) w)) := by
  rw [dBar_apply,F_atom,R_atom,I_atom]
  exact ((gr_first w).sub (gr_last w)).add (gr_inner (gr_inside w))

theorem gr_p (n : ℕ) : Gr deg 0 (p (k := k) n) := .basis _ (run_deg n)
theorem gr_h (n : ℕ) : Gr deg 1 (h (k := k) n) := by
  unfold h
  generalize Finset.antidiagonal n = t
  induction t using Finset.induction_on with
  | empty => simp; exact .zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact .add (.basis _ (ins_deg _ _)) ih

#print axioms gr_dBar
#print axioms gr_p
#print axioms gr_h
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
