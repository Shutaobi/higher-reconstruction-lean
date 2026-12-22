import HigherReconstruction.DiagonalSelectedTwPeel
/-! At an arbitrary probe T, the exact whole-suffix decomposition with
both its internal differential and its correct head component. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W U T : D} {i : Fin N}
    {q : ∀ i j, (L.hom (X j) (X i)).X 1} {n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

namespace Frame
variable (A : Frame L X q S U) (B : Frame L X q (insert i S) W)

def pack (b : (L.hom T (X i)).X n) (u : (L.hom T U).X n) : (L.hom T W).X n :=
  L.m (zero_add n) (B.inc i) b + L.m (zero_add n) (A.attachIn B) u

theorem read_head (hne : i ∉ S)
    (b : (L.hom T (X i)).X n) (u : (L.hom T U).X n) :
    L.m (zero_add n) (B.pr i) (A.pack B b u) = b := by
  rw [pack,map_add,← L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),
    B.diag _ (Finset.mem_insert_self _ _),(L.unit _).1,
    ← L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),A.p_enter B hne,
    map_zero,LinearMap.zero_apply,add_zero]

theorem read_tail (hne : i ∉ S)
    (b : (L.hom T (X i)).X n) (u : (L.hom T U).X n) :
    L.m (zero_add n) (A.attachOut B) (A.pack B b u) = u := by
  rw [pack,map_add,← L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),
    A.p_head B hne,map_zero,LinearMap.zero_apply,zero_add,
    ← L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),A.recover B,
    (L.unit _).1]

theorem pack_views (hne : i ∉ S) (z : (L.hom T W).X n) :
    A.pack B (L.m (zero_add n) (B.pr i) z) (L.m (zero_add n) (A.attachOut B) z) = z := by
  rw [pack,← L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),
    ← L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n) (A.attachIn B),
    ← LinearMap.add_apply,← map_add,A.restore B hne,(L.unit _).1]

theorem pack_add (b b' : (L.hom T (X i)).X n) (u u' : (L.hom T U).X n) :
    A.pack B b u + A.pack B b' u' = A.pack B (b + b') (u + u') := by
  simp only [pack,map_add]
  abel

theorem d_pack (hne : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0)
    (b : (L.hom T (X i)).X n) (u : (L.hom T U).X n) :
    (L.hom T W).d n (A.pack B b u) =
      A.pack B ((L.hom T (X i)).d n b + L.m (add_comm 1 n) (A.join (q i)) u)
        ((L.hom T U).d n u) := by
  rw [pack,map_add,L.leibniz,B.head_closed hz,map_zero,LinearMap.zero_apply,zero_add,
    L.leibniz,A.d_enter B hne,pack,map_add]
  change L.m (zero_add (n+1)) (B.inc i) ((L.hom T (X i)).d n b) +
        (L.m (add_comm 1 n) (L.m (zero_add 1) (B.inc i) (A.join (q i))) u +
         L.m (zero_add (n+1)) (A.attachIn B) ((L.hom T U).d n u)) = _
  rw [L.reassoc (zero_add 1) (add_comm 1 n) (add_comm 1 n) (zero_add (n+1)),← add_assoc]

/-- Consequently even a noncanonical input cochain has the correct
tail differential. All terms of the whole retained δ are used. -/
theorem tail_comm (hne : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0)
    (z : (L.hom T W).X n) :
    L.m (zero_add (n+1)) (A.attachOut B) ((L.hom T W).d n z) =
      (L.hom T U).d n (L.m (zero_add n) (A.attachOut B) z) := by
  conv_lhs => rw [← A.pack_views B hne z]
  rw [A.d_pack B hne hz,A.read_tail B hne]

#print axioms read_head
#print axioms read_tail
#print axioms pack_views
#print axioms d_pack
#print axioms tail_comm
end Frame
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
