import HigherReconstruction.DiagonalWalkNativeGraphPieces31

/-! Original triangular graph cochains are determined on the two
pure rails and the one genuine mixed seam. This checks all words:
any omitted pattern contains an actual zero slot. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable (F : L.Embedding M) {r : ℤ}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 149000
local notation "B" => (Table.Graph.glue F)

def nativeGraphMixedWalk31 {x y : T} {a b : S} {p : ℤ} (v : Walk L a b)
    (s : (M.hom y (F.obj a)).X p) (u : Walk M x y) : Walk B (.inr x) (.inl b) :=
  (v.map (Table.Graph.left F)).append (.cons s (u.map (Table.Graph.right F)))

theorem nativeGraphMixedWalk_deg31 {x y : T} {a b : S} {p : ℤ} (v : Walk L a b)
    (s : (M.hom y (F.obj a)).X p) (u : Walk M x y) :
    (nativeGraphMixedWalk31 F v s u).deg=v.deg+(p-1+u.deg) := by
  unfold nativeGraphMixedWalk31
  rw [deg_append,deg_cons,deg_map,deg_map]

theorem nativeGraphTermsExt31 {f g : TermsAt B r} (hf : Multilinear f) (hg : Multilinear g)
    (hL : ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+r=n),
      f (w.map (Table.Graph.left F)) (by rw [deg_map];exact h) =
        g (w.map (Table.Graph.left F)) (by rw [deg_map];exact h))
    (hR : ∀ {x y : T} {n : ℤ} (w : Walk M x y) (h : w.deg+r=n),
      f (w.map (Table.Graph.right F)) (by rw [deg_map];exact h) =
        g (w.map (Table.Graph.right F)) (by rw [deg_map];exact h))
    (hX : ∀ {x y : T} {a b : S} {p n : ℤ} (v : Walk L a b)
        (s : (M.hom y (F.obj a)).X p) (u : Walk M x y) (h : v.deg+(p-1+u.deg)+r=n),
      f (nativeGraphMixedWalk31 F v s u) (by rw [nativeGraphMixedWalk_deg31];exact h) =
        g (nativeGraphMixedWalk31 F v s u) (by rw [nativeGraphMixedWalk_deg31];exact h)) :
    @f=@g := by
  funext x y n w h
  rcases nativeGraphWord_piece31 F w with hgood | hbad
  · cases hgood with
    | left u => exact hL u (by rw [deg_map] at h;exact h)
    | right u => exact hR u (by rw [deg_map] at h;exact h)
    | mixed v s u =>
        have hd := nativeGraphMixedWalk_deg31 F v s u
        exact hX v s u (hd ▸ h)
  · exact (nativeGraphBadWord_eval31 F w hbad hf h).trans
      (nativeGraphBadWord_eval31 F w hbad hg h).symm

#print axioms nativeGraphMixedWalk_deg31
#print axioms nativeGraphTermsExt31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
