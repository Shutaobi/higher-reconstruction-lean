import HigherReconstruction.DiagonalSelectedTwProbe
import HigherReconstruction.DiagonalSelectedAttachedLadder

/-! Coordinate comparisons for the actual finite graded sums in the
dg realization of a twisted diagram. The inclusions are *not* cycles:
their differentials retain the chosen off-diagonal Taylor coefficients. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
  {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W V T : D} {p : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

/-- A graded (not closed) coordinate decomposition of a chosen suffix.
Only components on active slots are tested; no inactive slot is added
to the sum. The final equation names a cochain matrix, not a cone. -/
structure Frame (L : Table.{u,v,w} k D) (X : Fin N → D)
    (q : ∀ i j, (L.hom (X j) (X i)).X 1) (S : Finset (Fin N)) (W : D) where
  inc : ∀ j, (L.hom (X j) W).X 0
  pr : ∀ j, (L.hom W (X j)).X 0
  diag : ∀ j ∈ S, L.m (zero_add 0) (pr j) (inc j) = L.id (X j)
  off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L.m (zero_add 0) (pr i) (inc j) = 0
  total : (∑ j ∈ S, L.m (zero_add 0) (inc j) (pr j)) = L.id W
  column : ∀ j ∈ S, (L.hom (X j) W).d 0 (inc j) =
    ∑ i ∈ S, L.m (zero_add 1) (inc i) (q i j)

variable {q : ∀ i j, (L.hom (X j) (X i)).X 1}

namespace Frame
variable (R : Frame L X q S W)

/-- A family of homogeneous components assembled by the actual
projections, retaining *all* selected slots. -/
def join (a : ∀ i, (L.hom (X i) V).X p) : (L.hom W V).X p :=
  ∑ i ∈ S, L.m (add_zero p) (a i) (R.pr i)

theorem join_inc (a : ∀ i, (L.hom (X i) V).X p) {j : Fin N} (hj : j ∈ S) :
    L.m (add_zero p) (R.join a) (R.inc j) = a j := by
  rw [join,map_sum,LinearMap.sum_apply,Finset.sum_eq_single_of_mem j hj]
  · rw [L.reassoc (add_zero p) (add_zero p) (zero_add 0) (add_zero p),
      R.diag j hj,(L.unit _).2]
  · intro i hi hij
    rw [L.reassoc (add_zero p) (add_zero p) (zero_add 0) (add_zero p),
      R.off i hi j hj hij,map_zero]

theorem expand (a : (L.hom W V).X p) :
    R.join (fun j => L.m (add_zero p) a (R.inc j)) = a := by
  unfold join
  simp only [L.reassoc (add_zero p) (add_zero p) (zero_add 0) (add_zero p)]
  rw [← map_sum,R.total,(L.unit _).2]

include R in
theorem detect {a b : (L.hom W V).X p}
    (c : ∀ j ∈ S, L.m (add_zero p) a (R.inc j) = L.m (add_zero p) b (R.inc j)) :
    a = b := by
  refine (R.expand a).symm.trans (Eq.trans ?_ (R.expand b))
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun z => L.m (add_zero p) z (R.pr j)) (c j hj)

theorem pre_join (a : ∀ i, (L.hom (X i) V).X p)
    {n m : ℤ} (e : n + p = m) (b : (L.hom V T).X n) :
    L.m e b (R.join a) = R.join (fun i => L.m e b (a i)) := by
  rw [join,join,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (L.reassoc e (add_zero m) (add_zero p) e b (a i) (R.pr i)).symm

/-- The negative full row of the twisting matrix is the differential
of the projection.  This is deduced from the inclusion equations, not
a second assumption on the realization. -/
theorem d_pr {i : Fin N} (hi : i ∈ S) :
    (L.hom W (X i)).d 0 (R.pr i) = -(R.join (q i)) := by
  apply R.detect
  intro j hj
  have d : (L.hom (X j) (X i)).d 0 (L.m (zero_add 0) (R.pr i) (R.inc j)) = 0 := by
    by_cases e : i = j
    · subst i
      rw [R.diag _ hj,L.closed]
    · rw [R.off i hi j hj e,map_zero]
  rw [L.leibniz,R.column j hj,map_sum] at d
  have part : (∑ l ∈ S, L.m (zero_add 1) (R.pr i)
      (L.m (zero_add 1) (R.inc l) (q l j))) = q i j := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [← L.reassoc (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1),
        R.diag _ hi,(L.unit _).1]
    · intro l hl ne
      rw [← L.reassoc (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1),
        R.off i hi l hl ne.symm,map_zero,LinearMap.zero_apply]
  change L.m (add_zero 1) ((L.hom W (X i)).d 0 (R.pr i)) (R.inc j) +
    (∑ l ∈ S, L.m (zero_add 1) (R.pr i) (L.m (zero_add 1) (R.inc l) (q l j))) = 0 at d
  rw [part] at d
  rw [map_neg,LinearMap.neg_apply]
  exact (eq_neg_of_add_eq_zero_left d).trans (congrArg Neg.neg (R.join_inc (q i) hj).symm)

#print axioms join_inc
#print axioms detect
#print axioms d_pr
end Frame
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
