import HigherReconstruction.DiagonalSelectedTwSum
/-! Peel off a head slot in the graded sum model.  All claims refer to the
two given frames and their actual q. No cohomological retract is upgraded
to a shift or used to trivialize a probe comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
  {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W U : D} {i : Fin N}
  {q : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

namespace Frame
variable (A : Frame L X q S U) (B : Frame L X q (insert i S) W)

/-- The underlying tail inclusion in the larger object. -/
def attachIn : (L.hom U W).X 0 := A.join B.inc

/-- The underlying projection to the full tail; only tail rows occur. -/
def attachOut : (L.hom W U).X 0 :=
  ∑ j ∈ S, L.m (zero_add 0) (A.inc j) (B.pr j)

theorem enter {j : Fin N} (hj : j ∈ S) :
    L.m (zero_add 0) (A.attachIn B) (A.inc j) = B.inc j :=
  A.join_inc B.inc hj

theorem leave {j : Fin N} (hj : j ∈ S) :
    L.m (zero_add 0) (A.attachOut B) (B.inc j) = A.inc j := by
  rw [attachOut,map_sum,LinearMap.sum_apply,Finset.sum_eq_single_of_mem j hj]
  · rw [L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
      B.diag _ (Finset.mem_insert_of_mem hj),(L.unit _).2]
  · intro l hl ne
    rw [L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
      B.off _ (Finset.mem_insert_of_mem hl) _ (Finset.mem_insert_of_mem hj) ne,
      map_zero]

theorem recover :
    L.m (zero_add 0) (A.attachOut B) (A.attachIn B) = L.id U := by
  apply A.detect
  intro j hj
  rw [L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    A.enter B hj,A.leave B hj,(L.unit _).1]

theorem p_enter (hne : i ∉ S) : L.m (zero_add 0) (B.pr i) (A.attachIn B) = 0 := by
  apply A.detect
  intro j hj
  rw [L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    A.enter B hj,B.off i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
      (fun h => hne (h.symm ▸ hj)),map_zero,LinearMap.zero_apply]

theorem p_head (hne : i ∉ S) : L.m (zero_add 0) (A.attachOut B) (B.inc i) = 0 := by
  rw [attachOut,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    B.off _ (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
      (fun h => hne (h ▸ hj)),map_zero]

theorem restore (hne : i ∉ S) :
    L.m (zero_add 0) (B.inc i) (B.pr i) +
      L.m (zero_add 0) (A.attachIn B) (A.attachOut B) = L.id W := by
  rw [attachOut,map_sum,← B.total,Finset.sum_insert hne]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    A.enter B hj]

theorem head_closed (hz : ∀ j ∈ insert i S, q j i = 0) :
    (L.hom (X i) W).d 0 (B.inc i) = 0 := by
  rw [B.column i (Finset.mem_insert_self _ _)]
  exact Finset.sum_eq_zero (fun j hj => by rw [hz j hj,map_zero])

/-- Differentiate the actual full-tail inclusion.  The inner tail sums
cancel, leaving exactly the specified off-diagonal head row. -/
theorem d_enter (hne : i ∉ S) :
    (L.hom U W).d 0 (A.attachIn B) =
      L.m (zero_add 1) (B.inc i) (A.join (q i)) := by
  apply A.detect
  intro j hj
  have e := congrArg ((L.hom (X j) W).d 0) (A.enter B hj)
  rw [L.leibniz,B.column j (Finset.mem_insert_of_mem hj),Finset.sum_insert hne,
    A.column j hj,map_sum] at e
  have t (v : Fin N) (hv : v ∈ S) :
      L.m (zero_add 1) (A.attachIn B) (L.m (zero_add 1) (A.inc v) (q v j)) =
        L.m (zero_add 1) (B.inc v) (q v j) := by
    rw [← L.reassoc (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1),A.enter B hv]
  have x : L.m (add_zero 1) ((L.hom U W).d 0 (A.attachIn B)) (A.inc j) +
      (∑ v ∈ S, L.m (zero_add 1) (A.attachIn B) (L.m (zero_add 1) (A.inc v) (q v j))) =
      L.m (zero_add 1) (B.inc i) (q i j) +
      ∑ v ∈ S, L.m (zero_add 1) (B.inc v) (q v j) := e
  rw [Finset.sum_congr rfl t] at x
  exact (add_right_cancel x).trans
    ((L.reassoc (zero_add 1) (add_zero 1) (add_zero 1) (zero_add 1)
       (B.inc i) (A.join (q i)) (A.inc j)).trans
      (congrArg (L.m (zero_add 1) (B.inc i)) (A.join_inc (q i) hj))).symm

include B in
theorem row_closed (hne : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0) :
    (L.hom U (X i)).d 1 (A.join (q i)) = 0 := by
  have e := (L.hom U W).dd 0 (A.attachIn B)
  rw [A.d_enter B hne] at e
  change (L.hom U W).d 1 (L.m (zero_add 1) (B.inc i) (A.join (q i))) = 0 at e
  rw [L.leibniz,B.head_closed hz,map_zero,LinearMap.zero_apply,zero_add] at e
  have t : L.m (zero_add (1+1)) (B.inc i) ((L.hom U (X i)).d 1 (A.join (q i))) = 0 := e
  have u := congrArg (L.m (zero_add (1+1)) (B.pr i)) t
  rw [← L.reassoc (zero_add 0) (zero_add (1+1)) (zero_add (1+1)) (zero_add (1+1)),
    B.diag _ (Finset.mem_insert_self _ _),(L.unit _).1,map_zero] at u
  exact u

#print axioms recover
#print axioms restore
#print axioms d_enter
#print axioms row_closed
end Frame
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
