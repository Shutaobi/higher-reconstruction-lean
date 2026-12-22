import HigherReconstruction.PeifferLiteralFixedSameChoiceD2Values

/-! Take one value of a normalized Hochschild equation in the two original
coefficient modules, then evaluate by the separately checked pointwise leaf. -/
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
    let source : Omega k R := g₁.val (φ.symm a) (φ.symm b) (φ.symm c)
    let target : Omega k S := g₂.val a b c
    let boundary : Omega k S := FixedPhi.d2 Q.actions.left Q.actions.right f a b c
    Omega.unwrap (k:=k) (R:=S) boundary z₂ =
      Omega.unwrap (k:=k) (R:=R) (L.change.centre.symm (ε : Subring.center S) • source) z₁ -
        Omega.unwrap (k:=k) (R:=S) target z₂ := by
  let source : Omega k R := g₁.val (φ.symm a) (φ.symm b) (φ.symm c)
  let target : Omega k S := g₂.val a b c
  let boundary : Omega k S := FixedPhi.d2 Q.actions.left Q.actions.right f a b c
  have h : boundary = (ε : Subring.center S) • L.change.coeff.e source - target :=
    congrArg (fun α : B → B → B → Omega k S => α a b c) he.2
  exact L.pairedD2_eval_values ε source target boundary h z₁ z₂ hz

#print axioms pairedD2_eval
end HigherReconstruction.ResidueDual.Parameter.LocalMap
end
