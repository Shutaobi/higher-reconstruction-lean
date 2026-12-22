import HigherReconstruction.KZTrace
import HigherReconstruction.HHBCAnchorPacket

/-! Marked transfers only on the selected path, with two explicitly
designated endpoint frames. Moving the frame indices by equality is
permitted; replacing the target by a different minimal model is not. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells
universe u
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4200
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X} {p : Zigzag X.val Y.val}

def inFrames (Q : Frame X) (U : Frame Y) (p : Zigzag X.val Y.val) :
    Letters k Q.I ≃ₗ[k] Letters k U.I :=
  Q.mark.trans ((DFinsupp.mapRange.linearEquiv p.equiv).trans U.mark.symm)

structure Typed (Q : Frame X) (U : Frame Y) (p : Zigzag X.val Y.val) where
  f : List Q.I → Letters k U.I
  zero : f [] = 0
  strict : Strict Q.unit U.unit f
  first : unary f = (inFrames Q U p).toLinearMap
  chain : (expand f).comp Q.d = U.d.comp (expand f)
  proj : ∀ i, (project U.wt i).comp (expand f) = (expand f).comp (project Q.wt i)
  inverse : ∀ i, (project Q.wt i).comp (expand (backTerms f (inFrames Q U p) first)) =
    (expand (backTerms f (inFrames Q U p) first)).comp (project U.wt i)

/-- A marked path begins at the identity, then composes by *extracting*
the tensor-length one output. Its arity-zero part is automatically zero. -/
theorem trace_empty (T : Transfers F (X:=X) (Y:=Y) p) :
    (traverse F T).f [] = 0 := by
  have tr {A B : Live k} {a b : Letters k (F A).I ≃ₗ[k] Letters k (F B).I}
      (h : a = b) (f : Move F b) :
      (Eq.mpr (congrArg (Move F (X:=A) (Y:=B)) h) f).f [] = f.f [] := by
    subst b
    rfl
  have pair {A B C : Type u} (f : List A → Letters k B) (g : List B → Letters k C) :
      through f g [] = 0 := by
    apply extract_empty
    rw [LinearMap.comp_apply,show expand f 1 = 1 from expand_empty f]
    exact expand_empty _
  cases T with
  | nil =>
    rw [traverse]
    apply (tr (transport_nil F _) (Move.ident _)).trans
    exact extract_empty rfl
  | fwd e t u =>
    rw [traverse]
    apply (tr (transport_fwd F _ e) ((traverse F t).next u)).trans
    exact pair _ _
  | bwd e t u =>
    rw [traverse]
    apply (tr (transport_bwd F _ e) ((traverse F t).next u.inv)).trans
    exact pair _ _

def typed_of_frames (T : Transfers F (X:=X) (Y:=Y) p)
    (Q : Frame X) (U : Frame Y) (a : F X = Q) (b : F Y = U) : Typed Q U p := by
  subst Q
  subst U
  exact ⟨(traverse F T).f,trace_empty T,(traverse F T).st,(traverse F T).unary_eq,
    (traverse F T).bar,(traverse F T).grade,(traverse F T).inv.grade⟩

#print axioms inFrames
#print axioms Typed
#print axioms trace_empty
#print axioms typed_of_frames
end HigherReconstruction.HHPrimitive.Anchor
end
