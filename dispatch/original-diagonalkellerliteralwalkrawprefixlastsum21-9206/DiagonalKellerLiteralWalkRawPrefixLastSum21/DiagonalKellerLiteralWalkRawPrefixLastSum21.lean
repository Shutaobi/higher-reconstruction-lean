import HigherReconstruction.DiagonalKellerLiteralWalkRawPurePairRows21
import HigherReconstruction.DiagonalKellerLiteralWalkRawUnaryRows21

/-! A proof-only split of the same old finite scan sum, without
defining another roster: the existing inside projection, the
existing proper-pair projection, and the original last following.
The latter is the actual seam when the trailing word begins at P.
Both ordered endpoints and the homogeneous output degree are fixed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w h
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {V : Type h} [AddCommMonoid V]

private theorem rawKellerLastSum_assoc21 {a b c d : S}
    (v : Walk L c d) (w : Walk L b c) (u : Walk L a b) :
    (v.append w).append u=v.append (w.append u) := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (Walk.cons a) ih

private theorem rawKellerLastSum_rightNil21 {a b : S} (v : Walk L a b) :
    v.append (.nil a)=v := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (Walk.cons a) ih

private theorem rawKellerLastSum_followingCongr21 {a b c d : S} {p r n : ℤ}
    (f : TermsAt L r) (v v' : Walk L c d) (a₀ : (L.hom b c).X p) (u : Walk L a b)
    (h : v.deg+(p-1+u.deg)+r+1=n) (h' : v'.deg+(p-1+u.deg)+r+1=n) (e : v=v') :
    following f v a₀ u h=following f v' a₀ u h' := by
  cases e
  rfl

private theorem rawKellerLastSum_add21 (a b c d e : V) :
    a+(b+((c+d)+e))=((a+c)+(b+d))+e :=
  (congrArg (a+·) (add_assoc b (c+d) e).symm).trans
    ((add_assoc a (b+(c+d)) e).symm.trans
      ((congrArg (fun x => (a+x)+e) (add_left_comm b c d)).trans
        (congrArg (·+e) (add_assoc a c (b+d)).symm)))

private theorem rawKellerLastSum_prefixPairCons21 {x a b c d e : S} {j p r n : ℤ}
    (f : TermsAt L r) (v : Walk L d e) (b₀ : (L.hom c d).X j)
    (w : Walk L b c) (a₀ : (L.hom a b).X p) (u : Walk L x a) :
    let W := w.append (Walk.cons a₀ (.nil a))
    ∀ h : v.deg+(j-1+W.deg)+u.deg+r+1=n,
    rawKellerWalkPrefixPurePairRows21 f v (Walk.cons b₀ W) u h =
      following f v b₀ (W.append u) (by rw [Walk.deg_append]; omega) ::
        rawKellerWalkPrefixPurePairRows21 f (v.append (Walk.cons b₀ (.nil c))) W u
          (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]; omega) := by
  cases w <;> (intro W h; rfl)

theorem rawKellerWalkScanPrefixFaces_append_last_map_sum21 {x y a b c : S} {p r n : ℤ}
    (f : TermsAt L r) (g : (L.hom x c).X n → V)
    (w : Walk L a b) (a₀ : (L.hom y a).X p) (u : Walk L x y) :
    ∀ (v : Walk L b c) (h : v.deg+(w.append (Walk.cons a₀ (.nil y))).deg+u.deg+r+1=n),
    let W := w.append (Walk.cons a₀ (.nil y))
    let e : (v.append w).deg+(p-1+u.deg)+r+1=n := by
      rw [Walk.deg_append]
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil] at h
      omega
    ((rawKellerWalkScanPrefixFaces21 f v W u h).map g).sum =
      ((rawKellerWalkPrefixUnaryRows21 f v W u h).map g).sum+
        ((rawKellerWalkPrefixPurePairRows21 f v W u h).map g).sum+
        g (following f (v.append w) a₀ u e) := by
  induction w with
  | nil =>
    intro v h
    have h₀ : v.deg+(p-1+u.deg)+r+1=n := by
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil] at h
      omega
    have h₁ : (v.append (.nil a)).deg+(p-1+u.deg)+r+1=n := by
      rw [rawKellerLastSum_rightNil21]
      exact h₀
    let A := inside f v a₀ u h₀
    let B := following f v a₀ u h₀
    let B' := following f (v.append (.nil a)) a₀ u h₁
    have hb : B'=B := rawKellerLastSum_followingCongr21 f (v.append (.nil a)) v a₀ u h₁ h₀
      (rawKellerLastSum_rightNil21 v)
    change g A+(g B+0) = (g A+0)+0+g B'
    rw [hb]
    simp only [add_zero]
  | @cons b' c' j b₀ w ih =>
    intro v h
    let W := w.append (Walk.cons a₀ (.nil y))
    let v' := v.append (Walk.cons b₀ (.nil b'))
    have h₀ : v.deg+(j-1+W.deg)+u.deg+r+1=n := h
    have h₁ : v.deg+(j-1+(W.append u).deg)+r+1=n := by rw [Walk.deg_append]; omega
    have h₂ : v'.deg+W.deg+u.deg+r+1=n := by
      dsimp only [v']
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]
      omega
    have hW : W.deg=w.deg+(p-1+0) := Walk.deg_append w (Walk.cons a₀ (.nil y))
    have h₃ : (v'.append w).deg+(p-1+u.deg)+r+1=n := by
      rw [Walk.deg_append]
      omega
    let vp := v.append (Walk.cons b₀ w)
    have hv : v'.append w=vp := rawKellerLastSum_assoc21 v (Walk.cons b₀ (.nil b')) w
    have h₄ : vp.deg+(p-1+u.deg)+r+1=n := by rw [←hv]; exact h₃
    let A := inside f v b₀ (W.append u) h₁
    let B := following f v b₀ (W.append u) h₁
    let End := following f vp a₀ u h₄
    let R := rawKellerWalkScanPrefixFaces21 f v' W u h₂
    let UN := rawKellerWalkPrefixUnaryRows21 f v' W u h₂
    let PA := rawKellerWalkPrefixPurePairRows21 f v' W u h₂
    have hR : rawKellerWalkScanPrefixFaces21 f v (Walk.cons b₀ W) u h₀=A::B::R := rfl
    have hU : rawKellerWalkPrefixUnaryRows21 f v (Walk.cons b₀ W) u h₀=A::UN :=
      rawKellerWalkPrefixUnaryRows_cons21 f v b₀ W u h₀
    have hP : rawKellerWalkPrefixPurePairRows21 f v (Walk.cons b₀ W) u h₀=B::PA :=
      rawKellerLastSum_prefixPairCons21 f v b₀ w a₀ u h₀
    have hEnd : following f (v'.append w) a₀ u h₃=End :=
      rawKellerLastSum_followingCongr21 f (v'.append w) vp a₀ u h₃ h₄ hv
    have hRec : (R.map g).sum=(UN.map g).sum+(PA.map g).sum+g End :=
      (ih v' h₂).trans (congrArg (fun Z => (UN.map g).sum+(PA.map g).sum+g Z) hEnd)
    change ((rawKellerWalkScanPrefixFaces21 f v (Walk.cons b₀ W) u h₀).map g).sum =
      ((rawKellerWalkPrefixUnaryRows21 f v (Walk.cons b₀ W) u h₀).map g).sum+
        ((rawKellerWalkPrefixPurePairRows21 f v (Walk.cons b₀ W) u h₀).map g).sum+g End
    rw [hR,hU,hP]
    simp only [List.map_cons,List.sum_cons]
    rw [hRec]
    exact rawKellerLastSum_add21 _ _ _ _ _

#print axioms rawKellerWalkScanPrefixFaces_append_last_map_sum21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
