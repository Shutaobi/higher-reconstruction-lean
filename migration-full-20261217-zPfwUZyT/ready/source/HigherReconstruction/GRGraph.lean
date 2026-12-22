import HigherReconstruction.GZTheorem

/-!
# Actual deletion and reindexing of vertices and arrows
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')

/-- A concrete labelling of precisely the surviving vertices and
arrows. Neither arrow degrees nor path comparisons are assumed. -/
structure Relabel where
  v : I' → I
  a : J' → J
  vinj : Function.Injective v
  ainj : Function.Injective a
  vrange : ∀ i, i ≠ e ↔ ∃ j, v j = i
  arange : ∀ x, survives q e x ↔ ∃ y, a y = x
  src : ∀ x, q.src (a x) = v (r.src x)
  dst : ∀ x, q.dst (a x) = v (r.dst x)

def remove : GradedQuiver {i : I // i ≠ e} {a : J // survives q e a} where
  src a := ⟨q.src a.val,a.property.1⟩
  dst a := ⟨q.dst a.val,a.property.2⟩
  deg _ := 0

def actual : Relabel q e (remove q e) where
  v := Subtype.val
  a := Subtype.val
  vinj := Subtype.val_injective
  ainj := Subtype.val_injective
  vrange := fun i => ⟨fun h => ⟨⟨i,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩
  arange := fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩
  src := fun _ => rfl
  dst := fun _ => rfl

namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem vertex (i : I') : L.v i ≠ e := (L.vrange _).mpr ⟨i,rfl⟩
theorem arrow (x : J') : survives q e (L.a x) := (L.arange _).mpr ⟨x,rfl⟩

theorem lifts_word (w : List J) :
    Good (survives q e) w ↔ ∃ u : List J', u.map L.a = w := by
  induction w with
  | nil => exact ⟨fun _ => ⟨[],rfl⟩,fun _ => good_nil _⟩
  | cons x w ih =>
    rw [good_cons,L.arange,ih]
    constructor
    · rintro ⟨⟨a,rfl⟩,⟨u,rfl⟩⟩
      exact ⟨a::u,rfl⟩
    · rintro ⟨s,h⟩
      cases s with
      | nil => contradiction
      | cons a u =>
        obtain ⟨ha,hu⟩ := List.cons.inj h
        exact ⟨⟨_,ha⟩,⟨_,hu⟩⟩

theorem composable (v : I') (u : List J') :
    q.Composable (L.v v) (u.map L.a) ↔ r.Composable v u := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih =>
    simp only [List.map_cons,GradedQuiver.Composable,L.src,L.dst,ih,L.vinj.eq_iff]

theorem finish_eq (v : I') (u : List J') :
    finish q (L.v v) (u.map L.a) = L.v (finish r v u) := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih =>
    simp only [List.map_cons,finish,L.dst,ih]

theorem closed {u : List J'} (hne : u ≠ []) :
    HigherReconstruction.CompletedGinzburg.Closed q (u.map L.a) ↔
      HigherReconstruction.CompletedGinzburg.Closed r u := by
  constructor
  · rintro ⟨v,hv,hf⟩
    have hs := (safe_ends q e hv (fun h => hne (List.map_eq_nil_iff.mp h))
      ((L.lifts_word _).mpr ⟨u,rfl⟩)).1
    obtain ⟨v',rfl⟩ := (L.vrange v).mp hs
    exact ⟨v',(L.composable _ _).mp hv,L.vinj ((L.finish_eq _ _).symm.trans hf)⟩
  · rintro ⟨v,hv,hf⟩
    exact ⟨L.v v,(L.composable _ _).mpr hv,(L.finish_eq _ _).trans (congrArg L.v hf)⟩

#print axioms actual
#print axioms lifts_word
#print axioms closed
end Relabel
end HigherReconstruction.PCDual.GZ
