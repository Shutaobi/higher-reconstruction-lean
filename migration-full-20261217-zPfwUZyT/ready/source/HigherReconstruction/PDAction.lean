import HigherReconstruction.PDMult

/-!
# The actual word action on the pseudocompact side

First edge: δ(x h y)=(-1)^|x| xy.
Recursive edge: δ(x h y h z)=δ(x h y) h z−(-1)^|x| x h δ(y h z).
Here x can be an arbitrary completed prefix. In particular this
verifies both adjacent signs for all lengths, not just h and h².
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

namespace Edge

theorem lead_pair (A : Discrete k V) (B : Discrete k W) (x : Dual k V) (y : Dual k W)
    (u : V ⊗[k] W) :
    pairing x y ((lead A B).e u) = pairing (transpose A.sign x) y u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rw [lead_pure,pairing_apply,pairing_apply];rfl

theorem insert_pair (p : Arrow A (B.tensor C)) (x : Dual k W) (y : Dual k Z) :
    transpose (insert p).e (pairing x y) = p.mulTest (transpose B.sign x) y := by
  ext a
  rw [transpose_apply,insert_apply,lead_pair,Arrow.mulTest_apply]

theorem insert_homogeneous (p : Arrow A (B.tensor C)) {n : ℤ}
    {x : Dual k W} (hx : x ∈ B.pc.C n) (y : Dual k Z) :
    transpose (insert p).e (pairing x y) = Discrete.parity k n • p.mulTest x y := by
  have he : pairing (Discrete.parity k n • x) y =
      Discrete.parity k n • pairing x y := by
    apply TensorProduct.ext';intro u v
    rw [LinearMap.smul_apply,pairing_apply,pairing_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [insert_pair,pc_sign hx,Arrow.mulTest,he,map_smul]
  rfl

theorem push_pair (f : Edge A (A.join B)) (g : Edge C (B.join C))
    (x : Dual k V) (y : Dual k W) (z : Dual k Z) :
    transpose (push f g).e (pairing (pairing x y) z) =
      pairing (transpose f.e (pairing x y)) z -
      pairing (transpose A.sign x) (transpose g.e (pairing y z)) := by
  apply TensorProduct.ext';intro a c
  rw [transpose_apply,push_pure,map_sub,pairing_apply,pair_nest,
    LinearMap.sub_apply,pairing_apply,pairing_apply]
  rfl

theorem push_homogeneous (f : Edge A (A.join B)) (g : Edge C (B.join C))
    {n : ℤ} {x : Dual k V} (hx : x∈A.pc.C n) (y : Dual k W) (z : Dual k Z) :
    transpose (push f g).e (pairing (pairing x y) z) =
      pairing (transpose f.e (pairing x y)) z -
      Discrete.parity k n • pairing x (transpose g.e (pairing y z)) := by
  rw [push_pair,pc_sign hx]
  congr 1
  apply TensorProduct.ext';intro a b
  rw [LinearMap.smul_apply,pairing_apply,pairing_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc]
end Edge

namespace Pointed
variable (D : Pointed A)

theorem first_face {n : ℤ} {x : D.l.U.E} (hx : x ∈ D.l.U.data.pc.C n) (y : D.r.U.E) :
    D.cuts.faces.δ 0 (pairing x y) =
      Discrete.parity k n • D.mul (D.l.lift x) (D.r.lift y) := by
  rw [←D.prod_d]
  exact Edge.insert_homogeneous D.cuts.d hx y

theorem later_faces (q : ℕ)
    (x : (D.corners.pieces.first q).E) (y : D.corners.pieces.M.E) (z : D.corners.pieces.R.E) :
    D.cuts.faces.δ (q+1) (pairing (pairing x y) z) =
      pairing (transpose (D.cuts.branch q).e (pairing x y)) z -
      pairing (transpose (D.corners.pieces.first q).data.sign x)
        (D.cuts.r.mulTest (transpose D.corners.pieces.M.data.sign y) z) := by
  rw [← Edge.insert_pair]
  exact Edge.push_pair (D.cuts.branch q) (Edge.insert D.cuts.r) x y z

#print axioms first_face
#print axioms later_faces
end Pointed
end HigherReconstruction.PCDual

