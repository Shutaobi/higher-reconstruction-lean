import HigherReconstruction.DiagonalWalkRawScanPrefixFaces31

/-! The whole subsequent scan is linear once the varying letter lies in
its retained prefix. At the current head this proves the whole scan
linear in that first letter. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p q n : ℤ} {x y z d t m : S}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 125000

theorem followingVaryPrefix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L t d) (b : (L.hom m t).X q) (w : Walk L x m)
    (h : (v.deg+(p-1+u.deg))+(q-1+w.deg)+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      following (n:=n) f (v.append (.cons a u)) b w (by rw [deg_append,deg_cons]; exact h)) := by
  cases w with
  | nil =>
      refine (finalVaryPrefix31 hf v u b h).congr (fun a => ?_)
      exact (following_nil f (v.append (.cons a u)) b (by rw [deg_append,deg_cons]; exact h)).symm
  | cons c w =>
      refine (collapseVaryPrefix31 hf v u b c w h).congr (fun a => ?_)
      exact (following_cons f (v.append (.cons a u)) b c w
        (by rw [deg_append,deg_cons]; exact h)).symm

theorem scanVaryPrefix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (w : Walk L x t) :
    ∀ {d : S} (u : Walk L t d) (h : (v.deg+(p-1+u.deg))+w.deg+r+1=n),
      Vary31 k (fun a : (L.hom d y).X p =>
        scan (n:=n) f (v.append (.cons a u)) w (by rw [deg_append,deg_cons]; exact h)) := by
  induction w with
  | nil =>
      intro d u h
      exact ⟨0,fun a => rfl⟩
  | cons b w ih =>
      rename_i q
      intro d u h
      let u' := u.append (.cons b (.nil _))
      have eu : u'.deg=u.deg+(q-1+0) := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
      have h' : (v.deg+(p-1+u'.deg))+w.deg+r+1=n := by
        rw [eu]
        rw [deg_cons] at h
        omega
      have ha := insideVaryPrefix31 hf v u b w h
      have hb := followingVaryPrefix31 hf v u b w h
      have hc := ih u' h'
      refine ((ha.add hb).add hc).congr (fun a => ?_)
      have ee : ((v.append (.cons a u)).append (.cons b (.nil _))) = v.append (.cons a u') :=
        append_assoc31 (.cons b (.nil _)) (.cons a u) v
      rw [scan_cons]
      exact congrArg (_ + ·) (scan_congr f w ee.symm)

theorem scanVaryHead31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p => scan f v (.cons a u) h) := by
  have he : (v.deg+(p-1+(nil (L:=L) d).deg))+u.deg+r+1=n := by rw [deg_nil]; omega
  have ha := insideVaryCurrent31 hf v u h
  have hb := followingVaryCurrent31 hf v u h
  have hc := scanVaryPrefix31 hf v u (.nil d) he
  exact ((ha.add hb).add hc).congr (fun a => (scan_cons f v a u h).symm)

#print axioms followingVaryPrefix31
#print axioms scanVaryPrefix31
#print axioms scanVaryHead31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
