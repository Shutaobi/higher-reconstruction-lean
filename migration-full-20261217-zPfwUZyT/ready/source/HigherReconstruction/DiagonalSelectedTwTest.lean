import HigherReconstruction.DiagonalSelectedTwProbeSplit
import HigherReconstruction.DiagonalSelectedTwDown
/-! The test is formed from the actual full-tail desuspension and from
the actual chosen twisting matrix. No independent attaching row appears. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W U T Z : D} {i : Fin N}
    {q : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

namespace Frame
variable (A : Frame L X q S U) (B : Frame L X q (insert i S) W)
    (s : Down L Z U) (hne : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0)

def test (hne : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0) : L.Test Z (X i) W where
  f := L.zcomp (show (1:ℤ) + -1 = 0 by decide)
    (show L.ZMap U (X i) 1 from ⟨A.join (q i), A.row_closed B hne hz⟩) s.e
  i := ⟨B.inc i,B.head_closed hz⟩
  h := L.m (zero_add (-1)) (A.attachIn B) s.e.val
  dh := by
    rw [L.leibniz,A.d_enter B hne,show (L.hom Z U).d (-1) s.e.val = 0 from s.e.property,
      map_zero,twist_zero,add_zero]
    exact L.reassoc (zero_add 1) (show (1:ℤ)+ -1=0 by decide)
      (show (1:ℤ)+ -1=0 by decide) (zero_add 0) _ _ _

theorem test_row :
    (A.test B s hne hz).f.val =
      L.m (show (1:ℤ)+ -1=0 by decide)
        (∑ j ∈ S, L.m (add_zero 1) (q i j) (A.pr j)) s.e.val := rfl

theorem test_read (n : ℤ) (b : (L.hom T (X i)).X n) (a : (L.hom T Z).X (n+1)) :
    ((A.test B s hne hz).check T).app n (b,a) = A.pack B b (s.lower T n a) := by
  change L.m (zero_add n) (B.inc i) b +
      L.m (show -1+(n+1)=n by omega) (L.m (zero_add (-1)) (A.attachIn B) s.e.val) a = _
  rw [L.reassoc (zero_add (-1)) (show -1+(n+1)=n by omega)
    (show -1+(n+1)=n by omega) (zero_add n)]
  rfl

theorem test_head (n : ℤ) (z : (mappingCone (post T (A.test B s hne hz).f)).X n) :
    L.m (zero_add n) (B.pr i) (((A.test B s hne hz).check T).app n z) = z.1 := by
  rcases z with ⟨b,a⟩
  rw [A.test_read B s hne hz,A.read_head B hne]

theorem test_tail (n : ℤ) (z : (mappingCone (post T (A.test B s hne hz).f)).X n) :
    L.m (zero_add n) (A.attachOut B) (((A.test B s hne hz).check T).app n z) =
      s.lower T n z.2 := by
  rcases z with ⟨b,a⟩
  rw [A.test_read B s hne hz,A.read_tail B hne]

#print axioms test
#print axioms test_row
#print axioms test_read
end Frame
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
