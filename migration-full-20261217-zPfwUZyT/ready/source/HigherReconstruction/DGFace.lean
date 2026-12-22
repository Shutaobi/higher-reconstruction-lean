import HigherReconstruction.DGLocal

/-!
# Local identities for h-deletion next to a right coefficient

The same associativity equations govern cutting off the terminal
coefficient and following it by a new h; no coassociativity of an
enlarged coalgebra is assumed.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}


def sigma (A : Discrete k V) : Module.End k (Dual k V) := transpose A.sign

theorem sigma_pair (A : Discrete k V) (B : Discrete k W) (x : Dual k V) (y : Dual k W) :
    sigma (A.join B) (pairing x y) = -pairing (sigma A x) (sigma B y) := by
  apply TensorProduct.ext'; intro v w
  rw [sigma,transpose_apply,Discrete.join_sign,map_neg,pairing_apply,LinearMap.neg_apply,
    pairing_apply]
  rfl

theorem Arrow.sub_left (p : Arrow A (B.tensor C)) (x y : Dual k W) (z : Dual k X) :
    p.mulTest (x-y) z = p.mulTest x z - p.mulTest y z := by
  change p.bilinear (x-y) z = _
  rw [map_sub,LinearMap.sub_apply];rfl

theorem Arrow.neg_left (p : Arrow A (B.tensor C)) (x : Dual k W) (z : Dual k X) :
    p.mulTest (-x) z = -p.mulTest x z := by
  change p.bilinear (-x) z = _
  rw [map_neg,LinearMap.neg_apply];rfl

namespace Pieces
variable {P : Pieces k}
namespace Cuts
variable (a : Cuts P)

def beta (i : ℕ) : (P.first (i+1)).E →ₗ[k] (P.first i).E :=
  transpose (a.branch i).e

abbrev rho := a.faces.δ

theorem beta_zero (u : P.L.E) (v : P.M.E) :
    a.beta 0 (pairing u v) = a.l.mulTest (sigma P.L.data u) v :=
  Edge.insert_pair a.l u v

theorem rho_zero (u : P.L.E) (v : P.R.E) :
    a.rho 0 (pairing u v) = a.d.mulTest (sigma P.L.data u) v :=
  Edge.insert_pair a.d u v

theorem beta_step (i : ℕ) (u : (P.first i).E) (v w : P.M.E) :
    a.beta (i+1) (pairing (pairing u v) w) =
      pairing (a.beta i (pairing u v)) w -
      pairing (sigma (P.first i).data u) (a.m.mulTest (sigma P.M.data v) w) := by
  have h := Edge.push_pair (a.branch i) (Edge.insert a.m) u v w
  rw [Edge.insert_pair] at h
  exact h

theorem rho_step (i : ℕ) (u : (P.first i).E) (v : P.M.E) (w : P.R.E) :
    a.rho (i+1) (pairing (pairing u v) w) =
      pairing (a.beta i (pairing u v)) w -
      pairing (sigma (P.first i).data u) (a.r.mulTest (sigma P.M.data v) w) := by
  have h := Edge.push_pair (a.branch i) (Edge.insert a.r) u v w
  rw [Edge.insert_pair] at h
  exact h

structure Mixed (p : Products P) : Prop where
  drd : ∀ x y z, a.d.mulTest x (p.rd.mulTest y z) = p.dd.mulTest (a.d.mulTest x y) z
  drl : ∀ x y z, a.l.mulTest x (p.rl.mulTest y z) = p.dl.mulTest (a.d.mulTest x y) z
  mrd : ∀ x y z, a.r.mulTest x (p.rd.mulTest y z) = p.rd.mulTest (a.r.mulTest x y) z
  mrl : ∀ x y z, a.m.mulTest x (p.rl.mulTest y z) = p.rl.mulTest (a.r.mulTest x y) z

#print axioms rho_step
#print axioms beta_step
end Cuts
end Pieces

namespace Pointed
variable (D : Pointed A)

theorem mixed : D.cuts.Mixed D.products where
  drd := by
    intro x y z
    rw [D.prod_d,D.prod_dd,D.prod_d,D.prod_rd,D.assoc_mul]
  drl := by
    intro x y z
    apply D.l.lift_inj
    rw [D.prod_l,D.prod_rl,D.prod_dl,D.prod_d,D.assoc_mul]
  mrd := by
    intro x y z
    apply D.r.lift_inj
    rw [D.prod_r,D.prod_rd,D.prod_rd,D.prod_r,D.assoc_mul]
  mrl := by
    intro x y z
    apply D.m.lift_inj
    rw [D.prod_m,D.prod_rl,D.prod_rl,D.prod_r,D.assoc_mul]

#print axioms mixed
end Pointed
end HigherReconstruction.PCDual
