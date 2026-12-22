import HigherReconstruction.DiagonalWalkNativeGraphForbidden31

/-! All nonzero native cochain inputs in the original triangular
graph are pure left, pure right, or contain exactly one genuine
right-to-left seam with its prescribed M(b,F(a)) Hom complex. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open Table.Graph
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable (F : L.Embedding M) {x y : S ⊕ T}
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 151000
local notation "B" => (Table.Graph.glue F)

inductive NativeGraphGoodWord31 : {x y : S ⊕ T} → Walk B x y → Prop
  | left {x y : S} (w : Walk L x y) : NativeGraphGoodWord31 (w.map (Table.Graph.left F))
  | right {x y : T} (w : Walk M x y) : NativeGraphGoodWord31 (w.map (Table.Graph.right F))
  | mixed {x y : T} {a b : S} {p : ℤ} (v : Walk L a b)
      (s : (M.hom y (F.obj a)).X p) (u : Walk M x y) :
      NativeGraphGoodWord31 ((v.map (Table.Graph.left F)).append
        (.cons (L:=B) s (u.map (Table.Graph.right F))))

theorem nativeGraphWord_piece31 (w : Walk B x y) :
    NativeGraphGoodWord31 F w ∨ NativeGraphBadWord31 F w := by
  induction w with
  | nil =>
      cases x with
      | inl a => exact Or.inl (.left (.nil a))
      | inr a => exact Or.inl (.right (.nil a))
  | @cons y z p a w ih =>
      rcases ih with hg | hb
      · cases hg with
        | left u =>
            cases z with
            | inl c => exact Or.inl (.left (.cons a u))
            | inr c => exact Or.inr (nativeGraphBad_forbidden31 F a (u.map (Table.Graph.left F)))
        | right u =>
            cases z with
            | inl c => exact Or.inl (.mixed (.nil c) a u)
            | inr c => exact Or.inl (.right (.cons a u))
        | mixed v s u =>
            cases z with
            | inl c => exact Or.inl (.mixed (.cons a v) s u)
            | inr c => exact Or.inr (nativeGraphBad_forbidden31 F a
                ((v.map (Table.Graph.left F)).append (.cons s (u.map (Table.Graph.right F)))))
      · exact Or.inr (nativeGraphBad_cons31 F hb a)

theorem nativeGraphBadWord_eval31 (w : Walk B x y) (hw : NativeGraphBadWord31 F w)
    {r n : ℤ} {f : TermsAt B r} (hf : Multilinear f) (h : w.deg+r=n) : f w h=0 :=
  hw r n f hf (.nil y) h

#print axioms nativeGraphWord_piece31
#print axioms nativeGraphBadWord_eval31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
