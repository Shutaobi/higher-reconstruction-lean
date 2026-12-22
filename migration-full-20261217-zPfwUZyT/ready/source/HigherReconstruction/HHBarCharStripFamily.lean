import HigherReconstruction.HHBarCharStrip
import Mathlib.Data.Finset.Basic

/-! Pointwise identities are valid for arbitrary families. We only use
them to strip inside the finite-degree polynomial subgroup. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Strip
variable {M : Type*} [AddCommGroup M]


namespace Axis
variable {κ : Type*}

def spread (f : κ → M →+ M) : (κ → M) →+ (κ → M) where
  toFun z i := f i (z i)
  map_zero' := funext fun i => map_zero (f i)
  map_add' x y := funext fun i => map_add (f i) (x i) (y i)

theorem spread_iter (f : κ → M →+ M) (m : ℕ) (z : κ → M) (i : κ) :
    (spread f)^[m] z i = (f i)^[m] (z i) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (f i) ih

def family (B : κ → Axis M) (bound : ∃ r : ℕ, ∀ i z, (B i).N^[r] z = 0) : Axis (κ → M) where
  x := spread fun i => (B i).x
  N := spread fun i => (B i).N
  σ := spread fun i => (B i).σ
  reg z h := funext fun i => (B i).reg (z i) (congrFun h i)
  kill z := funext fun i => (B i).kill (z i)
  comm z := funext fun i => (B i).comm (z i)
  const z h := funext fun i => (B i).const (z i) (congrFun h i)
  nil := by
    obtain ⟨r,hr⟩ := bound
    exact ⟨r,fun z => funext fun i => (spread_iter _ r z i).trans (hr i _)⟩
  c := spread fun i => (B i).c
  a := spread fun i => (B i).a
  d := spread fun i => (B i).d
  cc z := funext fun i => (B i).cc (z i)
  ca z := funext fun i => (B i).ca (z i)
  dd z := funext fun i => (B i).dd (z i)
  dc z := funext fun i => (B i).dc (z i)
  da z := funext fun i => (B i).da (z i)
  stable z h g := funext fun i => (B i).stable (z i) (congrFun h i) (congrFun g i)
  cx z := funext fun i => (B i).cx (z i)
  cσ z := funext fun i => (B i).cσ (z i)
end Axis

variable {I : Type*} [DecidableEq I] {T : Finset I}
    (d : M →+ M) (sq : ∀ x, d (d x) = 0)
    (G : Finset I → AddSubgroup M) (L : AddSubgroup M) (Q : Finset I → M → Prop)
    (mono : ∀ S ⊆ T, ∀ x, Q T x → Q S x)
    (one : ∀ S, ∀ i ∈ T, i ∉ S → S ⊆ T →
      ∀ x ∈ G S, Q (insert i S) (d x) → ∃ v ∈ L, x - d v ∈ G (insert i S))

include sq mono one in
theorem reduce (x : M) (hx : x ∈ G ∅) (hd : Q T (d x)) :
    ∃ v ∈ L, x - d v ∈ G T := by
  suffices ∀ S ⊆ T, ∃ v ∈ L, x - d v ∈ G S from this T (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨0,L.zero_mem,by rw [map_zero,sub_zero]; exact hx⟩
  | @insert i S hi ih =>
    intro h
    have hs := Finset.Subset.trans (Finset.subset_insert i S) h
    obtain ⟨u,hu,e⟩ := ih hs
    obtain ⟨v,hv,f⟩ := one S i (h (Finset.mem_insert_self _ _)) hi hs _ e
      (by rw [map_sub,sq,sub_zero]; exact mono _ h _ hd)
    exact ⟨u+v,L.add_mem hu hv,by rw [map_add,← sub_sub]; exact f⟩

#print axioms reduce
#print axioms Axis.family
end HigherReconstruction.Characteristic.K.Strip
