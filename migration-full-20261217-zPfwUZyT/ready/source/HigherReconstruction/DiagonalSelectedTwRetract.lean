import HigherReconstruction.DiagonalSelectedTwRetractRows

/-! Assemble the marked Taylor rows in the *same* coordinate frame.
Only coordinates over active slots enter the maps, whereas the transfer
laws use the full (including inactive slots) matrix products. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalClasses DiagonalTower DiagonalWeights DiagonalEnriched
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
  {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W V T : D} {p : ℤ}
  {q : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

namespace Frame
variable (A : Frame L X q S W)

/-- A family of homogeneous arrows into the coordinates determines
the arrow into the graded sum, *without* a closedness requirement. -/
def gather (r : ∀ i, (L.hom T (X i)).X p) : (L.hom T W).X p :=
  ∑ i ∈ S, L.m (zero_add p) (A.inc i) (r i)

theorem pr_gather (r : ∀ i, (L.hom T (X i)).X p) {j : Fin N} (hj : j ∈ S) :
    L.m (zero_add p) (A.pr j) (A.gather r) = r j := by
  rw [gather,map_sum,Finset.sum_eq_single_of_mem j hj]
  · rw [← L.reassoc (zero_add 0) (zero_add p) (zero_add p) (zero_add p),
      A.diag j hj,(L.unit _).1]
  · intro i hi hij
    rw [← L.reassoc (zero_add 0) (zero_add p) (zero_add p) (zero_add p),
      A.off j hj i hi hij.symm,map_zero,LinearMap.zero_apply]

theorem gather_pr (x : (L.hom T W).X p) :
    A.gather (fun i => L.m (zero_add p) (A.pr i) x) = x := by
  unfold gather
  simp only [← L.reassoc (zero_add 0) (zero_add p) (zero_add p) (zero_add p)]
  rw [← LinearMap.sum_apply,← map_sum,A.total,(L.unit _).1]

include A in
theorem zero_of_pr (x : (L.hom T W).X p)
    (c : ∀ j ∈ S, L.m (zero_add p) (A.pr j) x = 0) : x = 0 := by
  refine (A.gather_pr x).symm.trans ?_
  exact Finset.sum_eq_zero (fun j hj => by simp only [c j hj,map_zero])

theorem join_gather (l : ∀ i, (L.hom (X i) V).X p) (r : ∀ i, (L.hom T (X i)).X 0)
    (out : ∀ i ∉ S, r i = 0) :
    L.m (add_zero p) (A.join l) (A.gather r) = ∑ j, L.m (add_zero p) (l j) (r j) := by
  rw [gather,map_sum]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ S) (fun i _ h => by rw [out i h,map_zero]))
  apply Finset.sum_congr rfl
  intro i hi
  rw [← L.reassoc (add_zero p) (add_zero p) (zero_add 0) (add_zero p), A.join_inc l hi]

end Frame
namespace Witness
variable (R : Witness L X q S T) (A : Frame L X q S W)

theorem inclusion :
    (L.hom T W).d 0 (A.gather R.ex) = 0 := by
  apply A.zero_of_pr
  intro i hi
  have e := congrArg ((L.hom T (X i)).d 0) (A.pr_gather R.ex hi)
  rw [L.leibniz,A.d_pr hi,map_neg,LinearMap.neg_apply] at e
  change -(L.m (add_zero 1) (A.join (q i)) (A.gather R.ex)) +
    L.m (zero_add 1) (A.pr i) ((L.hom T W).d 0 (A.gather R.ex)) =
    (L.hom T (X i)).d 0 (R.ex i) at e
  rw [A.join_gather _ R.ex R.outX] at e
  have f := R.dx i hi
  rw [← e] at f
  exact (neg_add_cancel_comm _ _).symm.trans f

theorem projection :
    (L.hom W T).d 0 (A.join R.ep) = 0 := by
  apply A.detect
  intro i hi
  have e := congrArg ((L.hom (X i) T).d 0) (A.join_inc R.ep hi)
  rw [L.leibniz,A.column i hi,R.dp i hi,map_sum] at e
  have h : (∑ j ∈ S, L.m (zero_add 1) (A.join R.ep) (L.m (zero_add 1) (A.inc j) (q j i))) =
      ∑ j, L.m (zero_add 1) (R.ep j) (q j i) := by
    refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ S)
      (fun j _ h => by rw [R.outP j h,map_zero,LinearMap.zero_apply]))
    apply Finset.sum_congr rfl
    intro j hj
    rw [← L.reassoc (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1),
      A.join_inc R.ep hj]
  change L.m (add_zero 1) ((L.hom W T).d 0 (A.join R.ep)) (A.inc i) +
    (∑ j ∈ S, L.m (zero_add 1) (A.join R.ep) (L.m (zero_add 1) (A.inc j) (q j i))) =
    ∑ j, L.m (zero_add 1) (R.ep j) (q j i) at e
  rw [h] at e
  rw [map_zero,LinearMap.zero_apply]
  exact add_right_cancel (e.trans (zero_add _).symm)

include R A in
theorem split : L.GrSplit T W 0 := by
  let x : L.ZMap T W 0 := ⟨A.gather R.ex,R.inclusion A⟩
  let y : L.ZMap W T 0 := ⟨A.join R.ep,R.projection A⟩
  refine ⟨cls (L.hom T W) 0 x,cls (L.hom W T) 0 y,?_⟩
  refine (L.comp_cls (zero_add (0:ℤ)) y x).trans ?_
  apply (cls_eq _ _).mpr
  apply (boundary_at (D:=L.hom T T) (n:=(-1:ℤ)) _).mpr
  refine ⟨R.h,?_⟩
  change (L.hom T T).d (-1) R.h = L.m (add_zero 0) (A.join R.ep) (A.gather R.ex) - L.id T
  rw [A.join_gather _ R.ex R.outX,R.dh]

#print axioms Frame.join_gather
#print axioms inclusion
#print axioms projection
#print axioms split
end Witness
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
