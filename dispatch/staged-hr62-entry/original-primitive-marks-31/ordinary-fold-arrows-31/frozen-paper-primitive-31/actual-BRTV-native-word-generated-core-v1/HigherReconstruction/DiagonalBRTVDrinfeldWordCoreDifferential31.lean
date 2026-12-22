import HigherReconstruction.DiagonalBRTVDrinfeldWordGenerated31

/-! Actual dg word subspace: the original differential preserves it by the
original Leibniz rule and the actual contraction of each marked label. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u v w t
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)

theorem actualWordGenerated_id31 (A : X) :
    Q.ActualWordGenerated31 0 (Q.dg.id A) := by
  rw [← Q.ingress.unit A]
  exact .source A A 0 (L.id A)

theorem actualWordGenerated_twist31 (p : ℤ) {A B : X} {n : ℤ}
    {x : (Q.dg.hom A B).X n} (hx : Q.ActualWordGenerated31 n x) :
    Q.ActualWordGenerated31 n (twist p x) := by
  unfold twist
  split
  · exact hx
  · change -x ∈ Q.actualWordSubmodule31 A B n
    exact (Q.actualWordSubmodule31 A B n).neg_mem hx

theorem actualWordGenerated_d31 {A B : X} {n : ℤ}
    {x : (Q.dg.hom A B).X n} (hx : Q.ActualWordGenerated31 n x) :
    Q.ActualWordGenerated31 (n+1) ((Q.dg.hom A B).d n x) := by
  induction hx with
  | source A B n x =>
    rw [(Q.ingress.map A B).comm]
    exact .source A B (n+1) ((L.hom A B).d n x)
  | epsilon A h =>
    have hu := Q.actualWordGenerated_id31 A
    exact (Q.d_epsilon A h).symm ▸ hu
  | zero A B n =>
    rw [map_zero]
    exact .zero A B (n+1)
  | @add A B n x y _ _ hx hy =>
    rw [map_add]
    exact .add hx hy
  | @smul a A B n x _ hx =>
    rw [map_smul]
    exact .smul a hx
  | @comp A B C p q n e x y hx hy hdx hdy =>
    rw [Q.dg.leibniz e]
    exact .add (.comp _ hdx hy) (Q.actualWordGenerated_twist31 p (.comp _ hx hdy))

#print axioms actualWordGenerated_id31
#print axioms actualWordGenerated_twist31
#print axioms actualWordGenerated_d31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
