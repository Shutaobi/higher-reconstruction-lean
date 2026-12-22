import HigherReconstruction.HRMarkedCFActualRefillPathTargetWords31

/-! The indexed target action reads precisely the subsequence of
coloured incoming arrows indexed by that target, without changing
their order. This is the Fin-indexed filter used by the actual graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {I : Type} {n : ℕ}

theorem cfActualRefillTargetColours_filter31 (rs : List (Option I))
    (p : Fin rs.length → Fin n) (i : Fin n) :
    cfActualRefillTargetColours31 rs p i =
      ((List.ofFn (fun j => (p j,rs.get j))).filter (fun a => i=a.1)).map Prod.snd := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have he : List.ofFn (fun j : Fin (rs.length+1) =>
        (p j,(r::rs).get j)) =
        (p (0 : Fin (rs.length+1)),r) ::
          List.ofFn (fun j : Fin rs.length => (p j.succ,rs.get j)) := by
      rw [List.ofFn_succ]
      rfl
    let g : List (Fin n × Option I) → List (Option I) :=
      fun z => (z.filter (fun a => i=a.1)).map Prod.snd
    change cfActualRefillTargetColours31 (r::rs) p i = g _
    refine Eq.trans ?_ (congrArg g he.symm)
    let tail := List.ofFn (fun j : Fin rs.length => (p j.succ,rs.get j))
    have ht : cfActualRefillTargetColours31 rs (fun j => p j.succ) i = g tail :=
      ih (fun j => p j.succ)
    change (if i=p (0 : Fin (rs.length+1)) then
        r :: cfActualRefillTargetColours31 rs (fun j => p j.succ) i
      else cfActualRefillTargetColours31 rs (fun j => p j.succ) i) = g ((p (0 : Fin (rs.length+1)),r)::tail)
    rw [ht]
    by_cases h : i = p (0 : Fin (rs.length+1)) <;> simp [g,h]

theorem cfActualListOfFn_filterRead31 {A B C : Type} {n : ℕ}
    (f : Fin n → A) (g : Fin n → B) (p : A → Bool) (q : B → Bool)
    (u : A → C) (v : B → C)
    (hp : ∀ i, p (f i)=q (g i)) (hv : ∀ i, u (f i)=v (g i)) :
    ((List.ofFn f).filter p).map u = ((List.ofFn g).filter q).map v := by
  have ef : List.ofFn f = (List.finRange n).map f := by
    rw [List.finRange,List.map_ofFn]
    rfl
  have eg : List.ofFn g = (List.finRange n).map g := by
    rw [List.finRange,List.map_ofFn]
    rfl
  rw [ef,eg,List.filter_map,List.filter_map,List.map_map,List.map_map]
  change ((List.finRange n).filter (fun i => p (f i))).map (fun i => u (f i)) =
    ((List.finRange n).filter (fun i => q (g i))).map (fun i => v (g i))
  rw [funext hp,funext hv]

#print axioms cfActualRefillTargetColours_filter31
#print axioms cfActualListOfFn_filterRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
