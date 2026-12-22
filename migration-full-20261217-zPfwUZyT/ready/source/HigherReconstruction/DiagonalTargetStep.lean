import HigherReconstruction.DiagonalKoszulComparison

/-!
# Removing one Koszul factor using an actual scalar null-homotopy
We only require separate null-homotopies. Neither squares nor pairwise
commutators of the homotopies are constrained. At a coordinate X the
corrected lift of g with d g = X r is g − H r. This is the retraction
of the split scalar cone, computed in the next lower quotient.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries DiagonalPowerBoxes DiagonalTower
universe u v w
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {D E : Cochain.{max u v,w} (R k I)}
    {s : Finset I} {a : I} {n : ℤ}
set_option maxHeartbeats 800000

structure Nulls (D : Cochain.{max u v,w} (R k I)) where
  H : I → ∀ n, D.X (n+1) →ₗ[R k I] D.X n
  cancel : ∀ a n x, D.d n (H a n x) + H a (n+1) (D.d (n+1) x) = (X a : R k I) • x

variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

theorem divide [DecidableEq I] {x : M} (h : x ∈ cut k M (insert a s) 0) :
    ∃ y : M, x - (X a : R k I) • y ∈ cut k M s 0 := by
  obtain ⟨y,b⟩ := (cut_insert s a 0 x).mp h
  exact ⟨y,by simpa only [Nat.zero_add,pow_one] using b⟩

theorem regular_at (b : Based.{max u v,w,0} D) (ha : a ∉ s)
    {x : D.X n} (h : (X a : R k I) • x ∈ cut k (D.X n) s 0) :
    x ∈ cut k (D.X n) s 0 :=
  cut_regular (b.basis n) s 0 ha x (by simpa only [Nat.zero_add,pow_one] using h)

theorem correct (b : Based.{max u v,w,0} D) (H : Nulls D) (ha : a ∉ s)
    {x : D.X n} {r : D.X (n+1)}
    (h : D.d n x - (X a : R k I) • r ∈ cut k (D.X (n+1)) s 0) :
    D.d n (x - H.H a n r) ∈ cut k (D.X (n+1)) s 0 := by
  have t := cut_map (D.d (n+1)) s 0 h
  rw [map_sub,D.dd,map_smul,zero_sub,Submodule.neg_mem_iff] at t
  have l := cut_map (H.H a (n+1)) s 0 (regular_at b ha t)
  rw [map_sub,eq_sub_of_add_eq (H.cancel a n r),sub_sub_eq_add_sub]
  convert Submodule.add_mem _ h l using 1
  abel

/-- A finite family of fixed closed arrows. F, G are precomposition
by them on two consecutive degrees; the H-square is strict. -/
structure Collection (D E : Cochain.{max u v,w} (R k I)) (B : Type) (n : ℤ) where
  y : Nulls D
  x : Nulls E
  deg : B → ℤ
  F : ∀ i, E.X (deg i) →ₗ[R k I] D.X (n+1)
  G : ∀ i, E.X (deg i+1) →ₗ[R k I] D.X (n+1+1)
  chain : ∀ i f, D.d (n+1) (F i f) = G i (E.d (deg i) f)
  natural : ∀ i a f, F i (x.H a (deg i) f) = y.H a (n+1) (G i f)

namespace Collection
variable (T : Collection D E B n)

def approximate (s : Finset I) (z : D.X (n+1)) : Prop :=
  ∃ f : ∀ i, E.X (T.deg i), (∀ i, E.d _ (f i) ∈ cut k _ s 0) ∧
    ∃ h : D.X n, (∑ i, T.F i (f i)) - z - D.d n h ∈ cut k (D.X (n+1)) s 0

theorem compatible (b : Based.{max u v,w,0} D) (ha : a ∉ s)
    (z : D.X (n+1)) (hz : D.d (n+1) z = 0) (h : D.X n) (l : D.X (n+1))
    (f : ∀ i, E.X (T.deg i)) (r : ∀ i, E.X (T.deg i+1))
    (hf : ∀ i, E.d _ (f i) - (X a : R k I) • r i ∈ cut k _ s 0)
    (hr : ((∑ i, T.F i (f i)) - z - D.d n h) - (X a : R k I) • l ∈ cut k (D.X (n+1)) s 0) :
    (∑ i, T.G i (r i)) - D.d (n+1) l ∈ cut k (D.X (n+1+1)) s 0 := by
  have g := cut_map (D.d (n+1)) s 0 hr
  have j : D.d (n+1) (D.d n h) = 0 := D.dd n _
  rw [map_sub,map_sub,map_sub,map_sum,hz,j,sub_zero,sub_zero,map_smul] at g
  simp only [T.chain] at g
  have e : ∑ i, T.G i (E.d _ (f i) - (X a : R k I) • r i) ∈ cut k (D.X (n+1+1)) s 0 :=
    Submodule.sum_mem _ fun i _ => cut_map (T.G i) _ _ (hf i)
  simp only [map_sub,map_smul,Finset.sum_sub_distrib,← Finset.smul_sum] at e
  apply regular_at b ha
  rw [smul_sub]
  convert Submodule.sub_mem _ g e using 1
  abel

#print axioms regular_at
#print axioms correct
#print axioms compatible
end Collection
end HigherReconstruction.PointRecovery
end
