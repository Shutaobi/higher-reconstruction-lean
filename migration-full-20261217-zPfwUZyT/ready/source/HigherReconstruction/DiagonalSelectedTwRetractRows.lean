import HigherReconstruction.DiagonalSelectedTwSum
/-! The raw push-forward data entering the actual two marked retractions;
no premise is a retract or a cohomology-level comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
universe u v w
variable {k : Type u} [Field k] {D : Type w} {N : ℕ}

structure Witness (L : Table.{u,v,w} k D) (X : Fin N → D)
    (q : ∀ i j, (L.hom (X j) (X i)).X 1) (S : Finset (Fin N)) (T : D) where
  ex : ∀ i, (L.hom T (X i)).X 0
  ep : ∀ i, (L.hom (X i) T).X 0
  h : (L.hom T T).X (-1)
  outX : ∀ i ∉ S, ex i = 0
  outP : ∀ i ∉ S, ep i = 0
  dx : ∀ i ∈ S, (L.hom T (X i)).d 0 (ex i) +
    (∑ j, L.m (show (1:ℤ)+0=0+1 by decide) (q i j) (ex j)) = 0
  dp : ∀ i ∈ S, (L.hom (X i) T).d 0 (ep i) =
    ∑ j, L.m (zero_add 1) (ep j) (q j i)
  dh : (L.hom T T).d (-1) h = (∑ i, L.m (zero_add 0) (ep i) (ex i)) - L.id T

end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
