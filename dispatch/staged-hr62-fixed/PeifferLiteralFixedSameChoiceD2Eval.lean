import HigherReconstruction.PeifferOmegaTransport

/-! Evaluate a normalized transported Hochschild coboundary on a paired point
of the literal principal-part modules. No orbit argument or model unfolds. -/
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

theorem pairedD2_eval (g₁ : P.actions.cycles) (g₂ : Q.actions.cycles)
    (ε : (Subring.center S)ˣ) (f : B → B → Omega k S)
    (he : L.change.Equation g₁ g₂ ε f) (a b c : B)
    (z₁ : Principal k R) (z₂ : Principal k S) (hz : L.loc z₁ = z₂) :
    Omega.unwrap (FixedPhi.d2 Q.actions.left Q.actions.right f a b c) z₂ =
      Omega.unwrap
        (L.change.centre.symm (ε : Subring.center S) • g₁.val (φ.symm a) (φ.symm b) (φ.symm c)) z₁ -
        Omega.unwrap (g₂.val a b c) z₂ := by
  let c₀ := L.change.centre.symm (ε : Subring.center S)
  have hc : L.change.centre c₀ = (ε : Subring.center S) :=
    L.change.centre.apply_symm_apply _
  have hcoeff (y : Omega k R) :
      (ε : Subring.center S) • L.change.coeff.e y = L.change.coeff.e (c₀ • y) :=
    ((L.change.ccomm c₀ y).trans
      (congrArg (fun r : Subring.center S => r • L.change.coeff.e y) hc)).symm
  have hD :
      FixedPhi.d2 Q.actions.left Q.actions.right f a b c =
        (ε : Subring.center S) • L.change.coeff.push3 g₁.val a b c - g₂.val a b c :=
    congrArg (fun α : B → B → B → Omega k S => α a b c) he.2
  have hb : L.loc.symm z₂ = z₁ :=
    (congrArg L.loc.symm hz).symm.trans (L.loc.symm_apply_apply z₁)
  rw [hD,map_sub,LinearMap.sub_apply]
  change
    Omega.unwrap ((ε : Subring.center S) •
      L.change.coeff.e (g₁.val (φ.symm a) (φ.symm b) (φ.symm c))) z₂ -
        Omega.unwrap (g₂.val a b c) z₂ = _
  rw [hcoeff,L.change_formula,hb]

#print axioms pairedD2_eval
end HigherReconstruction.ResidueDual.Parameter.LocalMap
end
