import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawActionRead31
import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordBasicRead31

/-! The actual decoder recovers every length block, via the verified
generator action followed by the finite-sum/tensor extensionality. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

theorem jetRawDecoder_block31 (n : ℕ) : ∀ A B q,
    (Q.jetRawDecoder31 A B q).comp (Q.literalRawBlockEval31 n A B q) =
      literalRawWordIn31 A B q n := by
  induction n with
  | zero =>
    intro A B q
    apply LinearMap.ext
    intro f
    change Q.jetRawAct31 A (add_zero q) ((Q.ingress.map A B).app q f)
        (literalRawWordIn31 A A 0 0 (L.id A)) =
      literalRawWordIn31 A B q 0 f
    rw [Q.jetRawAct_source31]
    exact jetRawHead_unitAtBase31 A B q f
  | succ n ih =>
    intro A B q
    apply DirectSum.linearMap_ext (R:=k) (M:=literalRawBlockCell31 L Acy n A B q)
    intro i
    apply TensorProduct.ext'
    intro x y
    change Q.jetRawDecoder31 A B q
        (Q.literalRawBlockEval31 (n+1) A B q (literalRawBlockPureIn31 n A B q i x y)) =
      literalRawWordIn31 A B q (n+1) (literalRawBlockPureIn31 n A B q i x y)
    have hp : Q.literalRawBlockEval31 (n+1) A B q (literalRawBlockPureIn31 n A B q i x y) =
        Q.dg.m (show (q+1-i.2)+(-1+i.2)=q by omega) ((Q.ingress.map i.1.val B).app (q+1-i.2) x)
          (Q.dg.m (show (-1:ℤ)+i.2=-1+i.2 from rfl) (Q.epsilon i.1.val i.1.property)
            (Q.literalRawBlockEval31 n A i.1.val i.2 y)) :=
      Q.literalRawBlockEval_pure31 n A B q i x y
    rw [hp,Q.jetRawDecoder_apply31,
      Q.jetRawAct_comp31 A (show (q+1-i.2)+(-1+i.2)=q by omega) (add_zero q)
        (add_zero (-1+i.2)) (show (q+1-i.2)+(-1+i.2)=q by omega),
      Q.jetRawAct_comp31 A (show (-1:ℤ)+i.2=-1+i.2 from rfl) (add_zero (-1+i.2))
        (add_zero i.2) (show (-1:ℤ)+i.2=-1+i.2 from rfl)]
    have ht : Q.jetRawAct31 A (add_zero i.2) (Q.literalRawBlockEval31 n A i.1.val i.2 y)
        (literalRawWordIn31 A A 0 0 (L.id A)) = literalRawWordIn31 A i.1.val i.2 n y :=
      LinearMap.congr_fun (ih A i.1.val i.2) y
    rw [ht,Q.jetRawAct_source31,Q.jetRawAct_epsilon31]
    exact jetRawHead_epsilon_pure31 n A B q i x y

#print axioms jetRawDecoder_block31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
