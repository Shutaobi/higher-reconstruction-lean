import HigherReconstruction.DGBoundary
import HigherReconstruction.DGGenerate
import HigherReconstruction.DGExternal

/-!
# Deleting h in a completed word followed by a terminal h

The final face contributes exactly (−1)^degree times right
multiplication by e, including words that already end in h.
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
open Pieces Pieces.Products Responsive
variable (D : Pointed A)

def glue (i : ℕ) (x : D.corners.pieces.At i) : D.corners.pieces.At (i+1) :=
  pairing ((D.products.headCut i).mulTest x D.eL.e) D.eR.e

theorem glue_weak (i : ℕ) : Responsive (D.glue i) :=
  (mulL (D.products.headCut i) D.eL.e).then_map (pairL D.eR.e)

theorem eL_fixed : transpose D.l.U.data.sign D.eL.e = D.eL.e := by
  simpa only [Discrete.parity,neg_zero,Int.toNat_zero,pow_zero,one_smul] using pc_sign D.eL.grade

theorem swing (v : D.r.U.E) :
    D.cuts.r.mulTest (sigma D.m.U.data (D.products.rl.mulTest v D.eL.e)) D.eR.e =
      D.products.rd.mulTest (sigma D.r.U.data v) D.e := by
  have hs : sigma D.m.U.data (D.products.rl.mulTest v D.eL.e) =
      D.products.rl.mulTest (sigma D.r.U.data v) D.eL.e := by
    have he := D.products.rl.mul_sign v D.eL.e
    change _ = D.products.rl.mulTest _ (transpose D.l.U.data.sign D.eL.e) at he
    rw [D.eL_fixed] at he
    exact he
  rw [hs]
  apply D.r.lift_inj
  rw [D.prod_r,D.prod_rl,D.lifted_eL,D.lifted_eR,D.prod_rd,D.assoc_mul,D.ee]

theorem glue_zero (x : Dual k V) :
    D.cuts.rho 0 (D.glue 0 x) = D.products.mul 0 0 (sigma A x) D.e := by
  have hs : sigma D.l.U.data (D.products.dl.mulTest x D.eL.e) =
      D.products.dl.mulTest (sigma A x) D.eL.e := by
    have he := D.products.dl.mul_sign x D.eL.e
    change _ = D.products.dl.mulTest _ (transpose D.l.U.data.sign D.eL.e) at he
    rw [D.eL_fixed] at he
    exact he
  have t := D.cuts.rho_zero (D.products.dl.mulTest x D.eL.e) D.eR.e
  refine t.trans ?_
  change D.cuts.d.mulTest (sigma D.l.U.data _) D.eR.e = D.products.dd.mulTest (sigma A x) D.e
  rw [hs,D.prod_d,D.prod_dl,D.lifted_eL,D.lifted_eR,D.prod_dd,D.assoc_mul,D.ee]

theorem glue_pair (i : ℕ) (u : (D.corners.pieces.first i).E) (v : D.r.U.E) :
    D.cuts.rho (i+1) (D.glue (i+1) (pairing u v)) =
      D.glue i (D.cuts.rho i (pairing u v)) +
        D.products.mul (i+1) 0 (sigma (D.corners.pieces.word (i+1)).data (pairing u v)) D.e := by
  have hs : sigma (D.corners.pieces.word (i+1)).data (pairing u v) =
      -pairing (sigma (D.corners.pieces.first i).data u) (sigma D.r.U.data v) :=
    sigma_pair _ _ u v
  have hg : D.glue (i+1) (pairing u v) = pairing (pairing u (D.products.rl.mulTest v D.eL.e)) D.eR.e :=
    congrArg (fun w => pairing w D.eR.e) (D.products.head_rule i u v D.eL.e)
  have hn (w : D.corners.pieces.At (i+1)) :
      D.products.mul (i+1) 0 (-w) D.e = -D.products.mul (i+1) 0 w D.e :=
    (D.products.split (i+1) 0).neg_left w D.e
  rw [hg,D.cuts.rho_step i u (D.products.rl.mulTest v D.eL.e) D.eR.e,
    D.mixed.first i u v D.eL.e,hs,hn,
    D.products.end_rule i (sigma (D.corners.pieces.first i).data u) (sigma D.r.U.data v) D.e,
    sub_eq_add_neg]
  exact congrArg (fun w : D.corners.pieces.At (i+1) =>
    D.glue i (D.cuts.rho i (pairing u v)) + -w)
      (congrArg (pairing (sigma (D.corners.pieces.first i).data u)) (D.swing v))

theorem glue_succ (i : ℕ) (x : D.corners.pieces.At (i+1)) :
    D.cuts.rho (i+1) (D.glue (i+1) x) =
      D.glue i (D.cuts.rho i x) +
        D.products.mul (i+1) 0 (sigma (D.corners.pieces.word (i+1)).data x) D.e := by
  refine Responsive.dense
    (f:=fun x : Dual k ((D.corners.pieces.first i).V ⊗[k] D.r.U.V) =>
      D.cuts.rho (i+1) (D.glue (i+1) x))
    (g:=fun x => D.glue i (D.cuts.rho i x) +
      D.products.mul (i+1) 0 (sigma (D.corners.pieces.word (i+1)).data x) D.e)
    ((D.glue_weak (i+1)).then_map (pre (D.cuts.next (i+1)).e))
    (((pre (D.cuts.next i).e).then_map (D.glue_weak i)).add
      ((pre (D.corners.pieces.word (i+1)).data.sign).then_map
        (D.products.mul_l (i+1) 0 D.e))) (D.glue_pair i) x

#print axioms glue_zero
#print axioms glue_succ
end Pointed
end HigherReconstruction.PCDual
