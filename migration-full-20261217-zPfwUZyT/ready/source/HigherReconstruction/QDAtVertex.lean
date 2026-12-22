import HigherReconstruction.QDGenerator

/-!
# The h loop is supported at the given vertex on both sides
-/
noncomputable section
namespace HigherReconstruction.PCDual.Pointed
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open Pieces.Products
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V : Type u}
  [AddCommGroup V] [Module k V] {A : Discrete k V}
  (D : Pointed A)

theorem vertexL : D.products.dl.mulTest D.e D.eL.e = D.eL.e := by
  apply D.l.lift_inj
  rw [D.prod_dl,D.lifted_eL,D.ee]

theorem vertexR : D.products.rd.mulTest D.eR.e D.e = D.eR.e := by
  apply D.r.lift_inj
  rw [D.prod_rd,D.lifted_eR,D.ee]

theorem ehWord : D.products.mul 0 1 D.e D.hWord = D.hWord := by
  have h := D.products.split_rule 0 0 D.e D.eL.e D.eR.e
  exact h.trans (congrArg (fun x => pairing x D.eR.e) D.vertexL)

theorem heWord : D.products.mul 1 0 D.hWord D.e = D.hWord := by
  have h := D.products.end_rule 0 D.eL.e D.eR.e D.e
  exact h.trans (congrArg (pairing D.eL.e) D.vertexR)

theorem eh : D.products.prod D.eWord D.h = D.h :=
  (D.products.prod_single 0 1 D.e D.hWord).trans
    (congrArg (put (P:=D.corners.pieces) 1) D.ehWord)

theorem he : D.products.prod D.h D.eWord = D.h :=
  (D.products.prod_single 1 0 D.hWord D.e).trans
    (congrArg (put (P:=D.corners.pieces) 1) D.heWord)

theorem vertex_mul : D.products.prod D.eWord D.eWord = D.eWord :=
  (D.products.prod_single 0 0 D.e D.e).trans
    (congrArg (put (P:=D.corners.pieces) 0) ((D.prod_dd D.e D.e).trans D.ee))

#print axioms eh
#print axioms he
#print axioms vertex_mul
end HigherReconstruction.PCDual.Pointed
