import HigherReconstruction.DiagonalWalkRawScanPrefixFaces31

/-! Faces strictly before the variable in the scan: an unchanged
variable stays a single slot after reassociating the same native word.
The immediate adjacent case uses the native bilinear composition. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p q j n : ℤ} {x y z d t m a₀ : S}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000

theorem slotVaryAfter31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L m z) (b : (L.hom t m).X q) (w : Walk L y t)
    (u : Walk L x d) (h : v.deg+(q-1+(w.deg+(p-1+u.deg)))+r=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      Slot (n:=n) f v (w.append (.cons a u)) (by rw [deg_append,deg_cons]; exact h) b) := by
  have e : (v.append (.cons b w)).deg+(p-1+u.deg)+r=n := by rw [deg_append,deg_cons]; omega
  obtain ⟨F,hF⟩ := hf (p:=p) (n:=n) (v.append (.cons b w)) u e
  refine ⟨F,fun a => ?_⟩
  have hW : v.append (.cons b (w.append (.cons a u))) = (v.append (.cons b w)).append (.cons a u) :=
    (append_assoc31 (.cons a u) (.cons b w) v).symm
  calc
    _ = Slot f (v.append (.cons b w)) u e a := term_congr f hW
    _ = _ := hF a

theorem insideVarySuffix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L m z) (b : (L.hom t m).X q) (w : Walk L y t)
    (u : Walk L x d) (h : v.deg+(q-1+(w.deg+(p-1+u.deg)))+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      inside (n:=n) f v b (w.append (.cons a u)) (by rw [deg_append,deg_cons]; exact h)) := by
  have e : v.deg+(q+1-1+(w.deg+(p-1+u.deg)))+r=n := by omega
  have hv := slotVaryAfter31 hf v ((L.hom t m).d q b) w u e
  let F := -(rawTwistLM31 (k:=k) ((L.hom x z).X n) (v.deg+r))
  refine (hv.after F).congr (fun a => ?_)
  have e' : v.deg+(q+1-1+(w.append (.cons a u)).deg)+r=n := by
    rw [deg_append,deg_cons]; exact e
  change -rawTwistLM31 (k:=k) _ (v.deg+r) (Slot f v (w.append (.cons a u)) e' ((L.hom t m).d q b)) = _
  exact congrArg Neg.neg (rawTwistLM31_apply (k:=k) _ _ _)

theorem collapseVarySuffix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L m z) (b : (L.hom t m).X q) (c : (L.hom a₀ t).X j)
    (w : Walk L y a₀) (u : Walk L x d)
    (h : v.deg+(q-1+(j-1+(w.deg+(p-1+u.deg))))+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      collapse (n:=n) f v b c (w.append (.cons a u)) (by rw [deg_append,deg_cons]; exact h)) := by
  have e : v.deg+(q+j-1+(w.deg+(p-1+u.deg)))+r=n := by omega
  have hv := slotVaryAfter31 hf v (L.m (rfl : q+j=q+j) b c) w u e
  let F := rawTwistLM31 (k:=k) ((L.hom x z).X n) (v.deg+r+(q-1))
  refine (hv.after F).congr (fun a => ?_)
  have e' : v.deg+(q+j-1+(w.append (.cons a u)).deg)+r=n := by
    rw [deg_append,deg_cons]; exact e
  change rawTwistLM31 (k:=k) _ (v.deg+r+(q-1)) (Slot f v (w.append (.cons a u)) e' (L.m rfl b c)) = _
  exact rawTwistLM31_apply (k:=k) _ _ _

theorem followingVarySuffix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L m z) (b : (L.hom t m).X q) (w : Walk L y t) (u : Walk L x d)
    (h : v.deg+(q-1+(w.deg+(p-1+u.deg)))+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      following (n:=n) f v b (w.append (.cons a u)) (by rw [deg_append,deg_cons]; exact h)) := by
  cases w with
  | nil =>
      have e : v.deg+(q-1+(p-1+u.deg))+r+1=n := by rw [deg_nil,zero_add] at h; exact h
      exact (collapseVaryNext31 hf v b u e).congr (fun a => (following_cons f v b a u e).symm)
  | cons c w =>
      rename_i j
      have e : v.deg+(q-1+(j-1+(w.deg+(p-1+u.deg))))+r+1=n := by rw [deg_cons] at h; omega
      refine (collapseVarySuffix31 hf v b c w u e).congr (fun a => ?_)
      exact (following_cons f v b c (w.append (.cons a u)) (by rw [deg_append,deg_cons]; exact e)).symm

#print axioms slotVaryAfter31
#print axioms insideVarySuffix31
#print axioms collapseVarySuffix31
#print axioms followingVarySuffix31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
