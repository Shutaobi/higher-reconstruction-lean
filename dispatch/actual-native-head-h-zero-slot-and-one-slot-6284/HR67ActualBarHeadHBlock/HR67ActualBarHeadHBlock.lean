import HigherReconstruction.OGModels

/-! The actual h multiplied on the left of a coefficient word. Its
one-h differential block is the negative suffix differential; the
dh=e term belongs to block zero. -/
noncomputable section
namespace HigherReconstruction.PCDual.Pointed
open CompletedFiltration PCTensor Pieces.Products
open scoped Classical TensorProduct
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] {A : Discrete k V}
variable (D : Pointed A)

def actualHeadHWord (x : Dual k V) : D.corners.pieces.Total :=
  D.products.prod D.h (D.base.f x)

theorem actualHeadHWord_put (x : Dual k V) :
    actualHeadHWord D x = put (P:=D.corners.pieces) 1 (pairing D.eL.e (D.r.cut x)) := by
  have hR : D.products.rd.mulTest D.eR.e x = D.r.cut x := by
    apply D.r.lift_inj
    rw [D.prod_rd, D.lifted_eR]
    exact (D.project_r x).symm
  have h : D.products.mul 1 0 D.hWord x = pairing D.eL.e (D.r.cut x) :=
    (D.products.end_rule 0 D.eL.e D.eR.e x).trans (congrArg (pairing D.eL.e) hR)
  change D.products.prod (put (P:=D.corners.pieces) 1 D.hWord) (put 0 x) = _
  rw [D.products.prod_single]
  exact congrArg (put (P:=D.corners.pieces) 1) h

theorem actualHeadHWord_d_slot_one (x : Dual k V) :
    D.bar.d (actualHeadHWord D x) 1 = -pairing D.eL.e (D.r.cut (A.pc.d x)) := by
  have hd := D.leibniz D.h_grade (D.base.f x)
  rw [D.dh, ← D.base.comm x] at hd
  have hz : D.products.prod D.eWord (D.base.f x) 1 = 0 := by
    change D.products.prod (D.base.f D.e) (D.base.f x) 1 = 0
    rw [D.base_mul]
    exact put_other 0 1 (by decide) _
  have hh : D.products.prod D.h (D.base.f (A.pc.d x)) 1 =
      pairing D.eL.e (D.r.cut (A.pc.d x)) := by
    change actualHeadHWord D (A.pc.d x) 1 = _
    rw [actualHeadHWord_put, put_apply]
  have hs : Discrete.parity k (-1) = -1 := by
    change (-1 : k) ^ (1 : ℕ) = -1
    exact pow_one _
  have he := congrArg (fun t : D.corners.pieces.Total => t 1) hd
  simpa only [actualHeadHWord, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, hz, hh,
    hs, neg_one_smul, zero_add] using he

#print axioms actualHeadHWord_put
#print axioms actualHeadHWord_d_slot_one
end HigherReconstruction.PCDual.Pointed
end
