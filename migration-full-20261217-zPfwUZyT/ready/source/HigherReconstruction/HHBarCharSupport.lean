import HigherReconstruction.HHBarCharAxes

/-! Exterior support without a basis of sorted monomials. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Residual
open CompletedDiagonalOperators KoszulExteriorCone

variable {R T I : Type*} [CommRing R] [CommRing T] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

theorem supported (allow : I → Prop) (P : Forms R I → Prop)
    (one : P 1)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ r : R, ∀ x, P x → P (r • x))
    (step : ∀ i, allow i → ∀ x, P x → P (put R i x))
    (z : Forms R I) (h : ∀ j, ¬allow j → take R j z = 0) : P z := by
  classical
  let blocked := (Finset.univ.filter fun i => ¬allow i).toList
  have mem (i : I) : i ∈ blocked ↔ ¬allow i := by simp [blocked]
  have zero : P 0 := by simpa using smul 0 1 one
  have fix := project_fixed blocked z (fun i hi => h i ((mem i).mp hi))
  rw [← fix]
  refine axes (fun x => P (project R blocked x)) ?_ ?_ ?_ ?_ z
  · dsimp only; rwa [project_one]
  · intro x y hx hy
    rw [map_add]
    exact add _ _ hx hy
  · intro r x hx
    rw [map_smul]
    exact smul _ _ hx
  · intro i x hx
    rw [project_put]
    split_ifs with hi
    · exact zero
    · exact step i (by by_contra hn; exact hi ((mem i).mpr hn)) _ hx

theorem scalar_of_killed (z : Forms R I) (h : ∀ i, take R i z = 0) :
    z = aug z • (1 : Forms R I) := by
  refine supported (fun _ => False) (fun x : Forms R I => x = aug x • (1 : Forms R I))
     ?_ ?_ ?_ ?_ z (fun i _ => h i)
  · dsimp only; rw [map_one, one_smul]
  · intro x y hx hy
    rw [map_add,add_smul,←hx,←hy]
  · intro r x hx
    rw [map_smul, smul_assoc, ← hx]
  · intro i hi; exact hi.elim

/-- An invariant family closed under contractions and killed by the
exterior augmentation contains only zero. The induction actually uses
the full anticommutation law (and the square-zero law on the pivot). -/
theorem detect (P : Forms R I → Prop)
    (closed : ∀ x, P x → ∀ i, P (take R i x))
    (van : ∀ x, P x → aug x = 0)
    (z : Forms R I) (hz : P z) : z = 0 := by
  suffices H : ∀ t : Finset I, ∀ x, P x → (∀ i ∉ t, take R i x = 0) → x = 0 from
    H Finset.univ z hz (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro x hx ha
    rw [scalar_of_killed x (fun i => ha i (Finset.notMem_empty i)),van _ hx,zero_smul]
  | @insert i t _ ih =>
    intro x hx ha
    have hi : take R i x = 0 := by
      refine ih _ (closed x hx i) ?_
      intro j hj
      by_cases e : j = i
      · subst j; exact CliffordAlgebra.contractLeft_contractLeft _ _
      have h := ha j (by simp [e,hj])
      exact (CliffordAlgebra.contractLeft_comm _ _ _).trans (by rw [h,map_zero,neg_zero])
    apply ih _ hx
    intro j hj
    by_cases e : j = i
    · rwa [e]
    exact ha j (by simp [e,hj])

#print axioms supported
#print axioms detect
end HigherReconstruction.Characteristic.Residual
