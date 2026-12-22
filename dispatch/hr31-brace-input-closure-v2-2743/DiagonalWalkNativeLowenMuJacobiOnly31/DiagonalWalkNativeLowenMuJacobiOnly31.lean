import HigherReconstruction.DiagonalWalkNativeLowenJacobiOnly31
import HigherReconstruction.DiagonalWalkNativeBraceInputClosure31

/-! The remaining phase-one Lowen input is exactly shifted Jacobi
with the original structural cochain. Multilinearity and both
negation rules are now from the literal native insertions. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 148000

def LiteralLowenMuJacobiOnly31 (L : Table.{u,v,w} k S) : Prop :=
  ∀ (p q : ℤ) (f : TermsAt L (p+1)) (g : TermsAt L (q+1)),
    Multilinear f → Multilinear g →
    ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+((p+q+1)+1)=n),
      nativeCommMu31 (commutator f g) w h =
        commutator (p:=p+1) (q:=q) (nativeCommMu31 f) g w (by omega) +
          twist p (commutator (p:=p) (q:=q+1) f (nativeCommMu31 g) w (by omega))

def LiteralLowenMuJacobiOnly31.toExactLaw (J : LiteralLowenMuJacobiOnly31 L) : LiteralLowenMuLaw31 L :=
  LiteralLowenJacobi31.withSigns
    { bracketLinear := fun _ _ _ _ hf hg => nativeCommutator_slotClosed31 hf hg
      jacobiMu := J }

#print axioms LiteralLowenMuJacobiOnly31.toExactLaw
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
