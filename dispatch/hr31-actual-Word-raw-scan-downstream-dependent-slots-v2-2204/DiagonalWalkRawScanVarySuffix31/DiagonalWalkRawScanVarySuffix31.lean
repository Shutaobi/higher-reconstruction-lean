import HigherReconstruction.DiagonalWalkRawScanVaryPrefix31
import HigherReconstruction.DiagonalWalkRawScanSuffixFaces31

/-! Every slot of the actual signed scan is linear. Induct over the
fixed word before the varying letter, using the known current and
already-scanned prefix cases at the first visit to that letter. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p n : ℤ} {x y z d t : S}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 125000

theorem scanVarySuffix31 {f : TermsAt L r} (hf : Multilinear f)
    (w : Walk L y t) (u : Walk L x d) :
    ∀ {z : S} (v : Walk L t z) (h : v.deg+(w.deg+(p-1+u.deg))+r+1=n),
      Vary31 k (fun a : (L.hom d y).X p =>
        scan (n:=n) f v (w.append (.cons a u)) (by rw [deg_append,deg_cons]; exact h)) := by
  induction w with
  | nil =>
      intro z v h
      have he : v.deg+(p-1+u.deg)+r+1=n := by rw [deg_nil,zero_add] at h; exact h
      exact scanVaryHead31 hf v u he
  | cons b w ih =>
      rename_i q
      intro z v h
      have hr : v.deg+(q-1+(w.deg+(p-1+u.deg)))+r+1=n := by rw [deg_cons] at h; omega
      let v' := v.append (.cons b (.nil _))
      have ev : v'.deg=v.deg+(q-1+0) := by
        dsimp [v']
        rw [deg_append,deg_cons,deg_nil]
      have ht : v'.deg+(w.deg+(p-1+u.deg))+r+1=n := by rw [ev]; omega
      have ha := insideVarySuffix31 hf v b w u hr
      have hb := followingVarySuffix31 hf v b w u hr
      have hc := ih v' ht
      refine ((ha.add hb).add hc).congr (fun a => ?_)
      have hs : v.deg+(q-1+(w.append (.cons a u)).deg)+r+1=n := by rw [deg_append,deg_cons]; exact hr
      exact (scan_cons f v b (w.append (.cons a u)) hs).symm

def scanTerms31 (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {_ y _} a h => scan f (.nil y) a (by rw [deg_nil,zero_add]; omega)

theorem scanTerms31_multilinear {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (scanTerms31 f) := by
  intro x y z d p n v u h
  have h' : (nil (L:=L) z).deg+(v.deg+(p-1+u.deg))+r+1=n := by rw [deg_nil,zero_add]; omega
  exact scanVarySuffix31 hf v u (.nil z) h'

#print axioms scanVarySuffix31
#print axioms scanTerms31_multilinear
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
