import HigherReconstruction.HHDGCoordinates
import HigherReconstruction.HHOppositeDG

/-!
# Graded opposite coordinates and the left action

All dg modules used in the cone argument are right modules over the
graded opposite, so degree-zero multiplication gives the required
*left* H⁰(Q)-action. In particular, no right Noetherian condition
on the negative cohomology groups is needed.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

open HHArityCone.Opposite
variable (P)

theorem op_grade {i : ℤ} {x : Q} (hx : x ∈ P.weight i) :
    toOpposite P x ∈ (oppositeSide P).weight i := by
  have h : P.weight i ≤ ((oppositeSide P).weight i).comap (toOpposite P).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨a,ha,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,LinearEquiv.coe_coe,toOpposite_apply,← ha]
    exact (oppositeSide P).atom_weight a
  exact h hx

theorem unop_grade {i : ℤ} {x : Qᵐᵒᵖ} (hx : x ∈ (oppositeSide P).weight i) :
    (toOpposite P).symm x ∈ P.weight i := by
  have h : (oppositeSide P).weight i ≤ (P.weight i).comap (toOpposite P).symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨a,ha,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,LinearEquiv.coe_coe,← toOpposite_apply,
       LinearEquiv.symm_apply_apply,← ha]
    exact P.atom_weight a
  exact h hx

theorem unop_d (x : Qᵐᵒᵖ) :
    (toOpposite P).symm ((oppositeSide P).dQ x) = P.dQ ((toOpposite P).symm x) := by
  apply (toOpposite P).injective
  rw [LinearEquiv.apply_symm_apply,toOpposite_dQ,LinearEquiv.apply_symm_apply]

theorem op_mul {x y : Q} {i j : ℤ} (hx : x ∈ P.weight i) (hy : y ∈ P.weight j) :
    toOpposite P (x*y) = koszulSign k (i*j) • (toOpposite P y * toOpposite P x) := by
  obtain ⟨x,rfl⟩ := P.unsuspend.surjective x
  obtain ⟨y,rfl⟩ := P.unsuspend.surjective y
  have h := P.pure_desuspension hx
  have e := P.pure_desuspension hy
  rw [LinearEquiv.symm_apply_apply] at h e
  exact toOpposite_mul P x y i j (fun a ha => by have := h a ha; omega)
    (fun a ha => by have := e a ha; omega)

theorem op_mul0 {x y : Q} {j : ℤ} (hx : x ∈ P.weight 0) (hy : y ∈ P.weight j) :
    toOpposite P (x*y) = toOpposite P y * toOpposite P x := by
  rw [op_mul P hx hy,zero_mul,sign_zero,one_smul]

theorem unop_mul0 {x : Q} {y : Qᵐᵒᵖ} {j : ℤ} (hx : x ∈ P.weight 0)
    (hy : y ∈ (oppositeSide P).weight j) :
    (toOpposite P).symm (y*toOpposite P x) = x*(toOpposite P).symm y := by
  apply (toOpposite P).injective
  rw [LinearEquiv.apply_symm_apply,op_mul0 P hx (unop_grade P hy),LinearEquiv.apply_symm_apply]

end
end HigherReconstruction.HHCells
