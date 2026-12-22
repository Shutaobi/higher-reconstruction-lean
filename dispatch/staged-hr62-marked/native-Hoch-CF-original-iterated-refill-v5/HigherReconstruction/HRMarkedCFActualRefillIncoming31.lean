import HigherReconstruction.HRMarkedCFActualRefillProduct31

/-! Expand all actual incoming derivatives at a collapsed target; the
order of the original incoming arrows is preserved, including successive
odd parity changes in the chosen input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def cfActualRefillAll31 (P : Palette k I) {n : ℕ} :
    List (Option I) → (Fin n → Exterior k I) → Exterior k I
  | [], x => (List.ofFn x).prod
  | r::rs, x => ∑ j : Fin n, cfActualRefillAll31 P rs (cfActualRefillState31 P r x j)

theorem cfActualIncoming_finsetSum31 (P : Palette k I) {J : Type}
    (s : Finset J) (x : J → Exterior k I) (hs : List (Hit k I)) :
    Laurent.incoming P (∑ j ∈ s, x j) hs = ∑ j ∈ s, Laurent.incoming P (x j) hs := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    change Laurent.incoming P (h.act P (∑ j ∈ s, x j)) hs =
      ∑ j ∈ s, Laurent.incoming P (h.act P (x j)) hs
    rw [map_sum,ih]

theorem cfActualIncoming_refillAll31 (P : Palette k I) {n : ℕ}
    (rs : List (Option I)) (x : Fin n → Exterior k I) :
    Laurent.incoming P (List.ofFn x).prod (rs.map (fun r => (flag r).hit k)) =
      cfActualRefillAll31 P rs x := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    change Laurent.incoming P (stepAt P r (List.ofFn x).prod)
        (rs.map (fun t => (flag t).hit k)) =
      ∑ j : Fin n, cfActualRefillAll31 P rs (cfActualRefillState31 P r x j)
    rw [cfActualStep_refillProduct31,cfActualIncoming_finsetSum31]
    exact Finset.sum_congr rfl (fun j _ => ih (cfActualRefillState31 P r x j))

def cfActualRefillPath31 (P : Palette k I) {n : ℕ} :
    (rs : List (Option I)) → (Fin rs.length → Fin n) →
      (Fin n → Exterior k I) → Exterior k I
  | [], _, x => (List.ofFn x).prod
  | r::rs, j, x => cfActualRefillPath31 P rs (fun i => j i.succ)
      (cfActualRefillState31 P r x (j (0 : Fin (rs.length+1))))

theorem cfActualRefillAll_pathSum31 (P : Palette k I) {n : ℕ}
    (rs : List (Option I)) (x : Fin n → Exterior k I) :
    cfActualRefillAll31 P rs x =
      ∑ j : Fin rs.length → Fin n, cfActualRefillPath31 P rs j x := by
  induction rs generalizing x with
  | nil => simp [cfActualRefillAll31,cfActualRefillPath31]
  | cons r rs ih =>
    let E := Fin.consEquiv (n:=rs.length) (fun _ => Fin n)
    refine Eq.trans ?_ (Equiv.sum_comp E (fun j => cfActualRefillPath31 P (r::rs) j x))
    rw [Fintype.sum_prod_type,cfActualRefillAll31]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    apply Finset.sum_congr rfl
    intro f _
    simp only [cfActualRefillPath31,E,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]

#print axioms cfActualIncoming_finsetSum31
#print axioms cfActualIncoming_refillAll31
#print axioms cfActualRefillAll_pathSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
