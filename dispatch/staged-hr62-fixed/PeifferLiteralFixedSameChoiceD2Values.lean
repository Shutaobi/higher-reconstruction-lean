import HigherReconstruction.PeifferOmegaTransport

/-! The scalar evaluation of a paired, transported coefficient equation.
Keep the three coefficients as named Omega elements, so no cycle-space
or action-space definition is unfolded to elaborate this leaf. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter.LocalMap
universe u
set_option maxHeartbeats 140000

variable {k A B R S : Type u} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  [Ring S] [Algebra (O k) S] [Algebra k S] [IsScalarTower k (O k) S]
  {P : Parameter k A R} {Q : Parameter k B S} {φ : A ≃ₐ[k] B}
  (L : LocalMap P Q φ)

theorem pairedD2_eval_values (ε : (Subring.center S)ˣ)
    (u : Omega k R) (v boundary : Omega k S)
    (he : boundary = (ε : Subring.center S) • L.change.coeff.e u - v)
    (z₁ : Principal k R) (z₂ : Principal k S) (hz : L.loc z₁ = z₂) :
    Omega.unwrap (k:=k) (R:=S) boundary z₂ =
      Omega.unwrap (k:=k) (R:=R) (L.change.centre.symm (ε : Subring.center S) • u) z₁ -
        Omega.unwrap (k:=k) (R:=S) v z₂ := by
  let c₀ := L.change.centre.symm (ε : Subring.center S)
  have hc : L.change.centre c₀ = (ε : Subring.center S) :=
    L.change.centre.apply_symm_apply _
  have hcoeff : (ε : Subring.center S) • L.change.coeff.e u = L.change.coeff.e (c₀ • u) :=
    ((L.change.ccomm c₀ u).trans
      (congrArg (fun r : Subring.center S => r • L.change.coeff.e u) hc)).symm
  have hb : L.loc.symm z₂ = z₁ :=
    (congrArg L.loc.symm hz).symm.trans (L.loc.symm_apply_apply z₁)
  rw [he,map_sub,LinearMap.sub_apply,hcoeff,L.change_formula,hb]

#print axioms pairedD2_eval_values
end HigherReconstruction.ResidueDual.Parameter.LocalMap
end
