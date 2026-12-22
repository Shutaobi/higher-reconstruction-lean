import HigherReconstruction.DiagonalSelectedTwTest
/-! The arbitrary ambient probe cone comparison, with no strict inverse
or separately chosen cohomology comparison for the signed shift. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W U T Z : D} {i : Fin N}
    {q : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

namespace Frame
variable (A : Frame L X q S U) (B : Frame L X q (insert i S) W)
    (s : Down L Z U) (hne : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0)

/- Fix the primitive of the tail first, then read the mandatory
correction to the head; the latter uses the full off-diagonal row. -/
include hne hz in
theorem solve_check (n : ℤ) (z : (L.hom T W).X (n+1))
    (u : (L.hom T U).X n) (x : (L.hom T Z).X (n+1+1))
    (hu : (L.hom T U).d n u + s.lower T (n+1) x = L.m (zero_add (n+1)) (A.attachOut B) z) :
    (L.hom T W).d n (A.pack B 0 u) + ((A.test B s hne hz).check T).app (n+1)
      (L.m (zero_add (n+1)) (B.pr i) z - L.m (add_comm 1 n) (A.join (q i)) u,x) = z := by
  rw [A.d_pack B hne hz,A.test_read B s hne hz,map_zero,zero_add,
    A.pack_add B,hu,add_sub_cancel,A.pack_views B hne]

/-- Filter the cone of the specific evaluation by the two rows.
No hypothesis asserts probe-wise representability or a quasi-isomorphism. -/
theorem represents : (A.test B s hne hz).represents := by
  intro T
  let C := (A.test B s hne hz).check T
  let D' := mappingCone (post T (A.test B s hne hz).f)
  apply quasi_of_acyclic
  rintro n ⟨z,b,a⟩ h
  have e : (L.hom T W).d (n+1) z + C.app (n+1+1) (b,a) = 0 :=
    congrArg Prod.fst h
  have da : (L.hom T Z).d (n+1+1+1) a = 0 := by
    have f : - - (L.hom T Z).d (n+1+1+1) a = 0 :=
      congrArg (fun t => t.2.2) h
    rwa [neg_neg] at f
  have tail := congrArg (L.m (zero_add (n+1+1)) (A.attachOut B)) e
  rw [map_add,A.tail_comm B hne hz,show C = _ from rfl,
    A.test_tail B s hne hz,map_zero] at tail
  obtain ⟨u,x,hu,hx⟩ := s.solve n (L.m (zero_add (n+1)) (A.attachOut B) z) a da tail
  let y : D'.X (n+1) :=
    (L.m (zero_add (n+1)) (B.pr i) z - L.m (add_comm 1 n) (A.join (q i)) u,x)
  have f : (L.hom T W).d n (A.pack B 0 u) + C.app (n+1) y = z :=
    A.solve_check B s hne hz n z u x hu
  refine ⟨(A.pack B 0 u,y),Prod.ext f (Prod.ext ?_ ?_)⟩
  · have rel : C.app (n+1+1) (-(D'.d (n+1) y)) = C.app (n+1+1) (b,a) := by
      rw [map_neg,← C.comm]
      rw [← f,map_add,(L.hom T W).dd,zero_add] at e
      exact (eq_neg_of_add_eq_zero_right e).symm
    exact (A.test_head B s hne hz _ (-(D'.d (n+1) y))).symm.trans
      ((congrArg (L.m (zero_add (n+1+1)) (B.pr i)) rel).trans
        (A.test_head B s hne hz _ (b,a)))
  · change - -(L.hom T Z).d (n+1+1) x = a
    rwa [neg_neg]

include A B s hne hz in
theorem isCone : L.IsCone Z (X i) W :=
  ⟨A.test B s hne hz,A.represents B s hne hz⟩

#print axioms solve_check
#print axioms represents
#print axioms isCone
end Frame
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
