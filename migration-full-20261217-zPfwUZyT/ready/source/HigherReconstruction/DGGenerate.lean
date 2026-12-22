import HigherReconstruction.DGFamily
import HigherReconstruction.QDAtVertex

/-!
# Dense word induction from coefficients and h

Every completed word is weakly generated from products of ordinary
coefficients and h. Equalities on such products extend only under
explicit coordinate control in h-count and finite test dependence.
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

namespace Pointed
open Pieces Pieces.Products
variable (D : Pointed A)

theorem dl_lift (x : D.l.U.E) :
    D.products.dl.mulTest (D.l.lift x) D.eL.e = x := by
  apply D.l.lift_inj
  rw [D.prod_dl,D.lifted_eL,D.fixed_l]

theorem rd_lift (x : D.r.U.E) :
    D.products.rd.mulTest D.eR.e (D.r.lift x) = x := by
  apply D.r.lift_inj
  rw [D.prod_rd,D.lifted_eR,D.fixed_r]

def mr (x : D.m.U.E) : D.r.U.E := D.r.cut (D.m.lift x)

theorem mr_lift (x : D.m.U.E) : D.r.lift (D.mr x) = D.m.lift x :=
  (D.project_r _).trans (D.el x)

theorem rl_lift (x : D.m.U.E) :
    D.products.rl.mulTest (D.mr x) D.eL.e = x := by
  apply D.m.lift_inj
  rw [D.prod_rl,D.mr_lift,D.lifted_eL,D.er]

theorem append_h (i : ℕ) (x : D.corners.pieces.At i) :
    D.products.prod (put i x) D.h =
      put (P:=D.corners.pieces) (i+1)
        (pairing ((D.products.headCut i).mulTest x D.eL.e) D.eR.e) :=
  (D.products.prod_single i 1 x D.hWord).trans
    (congrArg (put (P:=D.corners.pieces) (i+1))
      (D.products.split_rule i 0 x D.eL.e D.eR.e))

theorem complete_h (i : ℕ) (x : D.corners.pieces.At i) (w : D.r.U.E) :
    D.products.prod (D.products.prod (put i x) D.h) (put 0 (D.r.lift w)) =
      put (P:=D.corners.pieces) (i+1)
        (pairing ((D.products.headCut i).mulTest x D.eL.e) w) := by
  rw [D.append_h,D.products.prod_single]
  exact congrArg (put (P:=D.corners.pieces) (i+1))
    ((D.products.end_rule i ((D.products.headCut i).mulTest x D.eL.e) D.eR.e
      (D.r.lift w)).trans (congrArg (pairing _) (D.rd_lift w)))

theorem full_generation {T : Type u}
    (f g : T → D.corners.pieces.Total → D.corners.pieces.Total)
    (hf : ∀ t, FiniteInput (f t)) (hg : ∀ t, FiniteInput (g t))
    (rf : ∀ t i, Family (fun x : D.corners.pieces.At i => f t (put i x)))
    (rg : ∀ t i, Family (fun x : D.corners.pieces.At i => g t (put i x)))
    (h0 : ∀ t x, f t (put 0 x) = g t (put 0 x))
    (step : ∀ i x, (∀ t, f t (put i x) = g t (put i x)) →
      ∀ t y, f t (D.products.prod (D.products.prod (put i x) D.h) (put 0 y)) =
        g t (D.products.prod (D.products.prod (put i x) D.h) (put 0 y)))
    (t : T) (z : D.corners.pieces.Total) : f t z = g t z := by
  refine (hf t).spread (hg t) ?_ z
  intro i x
  clear z
  induction i generalizing t with
  | zero => exact h0 t x
  | succ i ih =>
    have hs (v : D.corners.pieces.At i) (r : D.r.U.E) :
        f t (put (P:=D.corners.pieces) (i+1)
          (pairing ((D.products.headCut i).mulTest v D.eL.e) r)) =
        g t (put (P:=D.corners.pieces) (i+1)
          (pairing ((D.products.headCut i).mulTest v D.eL.e) r)) := by
      rw [← D.complete_h]
      exact step i v (fun t' => ih t' v) t _
    let F := fun v : Dual k ((D.corners.pieces.first i).V ⊗[k] D.r.U.V) =>
      f t (put (i+1) v)
    let G := fun v : Dual k ((D.corners.pieces.first i).V ⊗[k] D.r.U.V) =>
      g t (put (i+1) v)
    have hF : Family F := rf t (i+1)
    have hG : Family G := rg t (i+1)
    refine hF.dense hG ?_ x
    intro u r
    cases i with
    | zero =>
      have h := hs (D.l.lift u) r
      change f t (put (P:=D.corners.pieces) 1
        (pairing (D.products.dl.mulTest (D.l.lift u) D.eL.e) r)) =
        g t (put (P:=D.corners.pieces) 1
        (pairing (D.products.dl.mulTest (D.l.lift u) D.eL.e) r)) at h
      rw [D.dl_lift] at h
      exact h
    | succ i =>
      refine Family.dense
        (f:=fun w : Dual k ((D.corners.pieces.first i).V ⊗[k] D.m.U.V) => F (pairing w r))
        (g:=fun w => G (pairing w r))
        (hF.through (Responsive.pairL r)) (hG.through (Responsive.pairL r)) ?_ u
      intro a b
      have h := hs (pairing a (D.mr b)) r
      have he : (D.products.headCut (i+1)).mulTest (pairing a (D.mr b)) D.eL.e =
          pairing a b :=
        (D.products.head_rule i a (D.mr b) D.eL.e).trans (congrArg (pairing a) (D.rl_lift b))
      rw [he] at h
      exact h

#print axioms append_h
#print axioms full_generation
end Pointed
end HigherReconstruction.PCDual
