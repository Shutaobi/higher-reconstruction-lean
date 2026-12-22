import HigherReconstruction.DiagonalKellerLiteralWalkRawPurePairRows21
import HigherReconstruction.DiagonalWalkNativeHochShape31

/-! In the actual old pure-pair list, skipping the number of
slots in a preceding Walk advances that same Walk to the processed
prefix. This is an ordered list equality at the original two
endpoints and output degree, not an equality of sets of faces. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y a b c : S} {p r n : ℤ}

private theorem rawKellerPairRows_drop_one21 (f : TermsAt L r) (v : Walk L c b)
    (a₀ : (L.hom a c).X p) (w : Walk L y a) (u : Walk L x y)
    (h : v.deg+(p-1+w.deg)+u.deg+r+1=n) :
    (rawKellerWalkPrefixPurePairRows21 f v (Walk.cons a₀ w) u h).drop 1 =
      rawKellerWalkPrefixPurePairRows21 f (v.append (Walk.cons a₀ (.nil a))) w u
        (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]; omega) := by
  cases w with
  | nil => rfl
  | cons a₁ w =>
    exact congrArg (List.drop 1) (rawKellerWalkPrefixPurePairRows_cons_cons21 f v a₀ a₁ w u h)

private theorem rawKellerPairRows_processed_congr21 (f : TermsAt L r)
    (v v' : Walk L c b) (w : Walk L y c) (u : Walk L x y)
    (h : v.deg+w.deg+u.deg+r+1=n) (h' : v'.deg+w.deg+u.deg+r+1=n) (e : v=v') :
    rawKellerWalkPrefixPurePairRows21 f v w u h = rawKellerWalkPrefixPurePairRows21 f v' w u h' := by
  cases e
  rfl

private theorem rawKellerPairWalk_append_assoc21 {x y z t : S}
    (v : Walk L z t) (w : Walk L y z) (u : Walk L x y) :
    (v.append w).append u=v.append (w.append u) := by
  induction v with
  | nil => rfl
  | cons b v ih => exact congrArg (Walk.cons b) ih

private theorem rawKellerPairWalk_append_right_nil21 (v : Walk L y b) :
    v.append (.nil y)=v := by
  induction v with
  | nil => rfl
  | cons b v ih => exact congrArg (Walk.cons b) ih

private theorem rawKellerPairList_drop_addOne21 {V : Type*} (l : List V) (i : ℕ) :
    l.drop (i+1)=(l.drop 1).drop i := by
  cases l with
  | nil => simp
  | cons => rfl

theorem rawKellerWalkPrefixPurePairRows_drop_append21 (f : TermsAt L r)
    (w : Walk L a c) (s : Walk L y a) (u : Walk L x y) :
    ∀ (v : Walk L c b) (h : v.deg+(w.append s).deg+u.deg+r+1=n),
      (rawKellerWalkPrefixPurePairRows21 f v (w.append s) u h).drop
        (nativeHochLength31 (nativeHochShapeOf31 w)) =
        rawKellerWalkPrefixPurePairRows21 f (v.append w) s u
          (by rw [Walk.deg_append]; rw [Walk.deg_append] at h; omega) := by
  induction w with
  | nil =>
    intro v h
    have hh : (v.append (.nil a)).deg+s.deg+u.deg+r+1=n := by
      rw [rawKellerPairWalk_append_right_nil21 v]
      exact h
    exact rawKellerPairRows_processed_congr21 f v (v.append (.nil a)) s u h hh
      (rawKellerPairWalk_append_right_nil21 v).symm
  | cons d w ih =>
    intro v h
    let v' := v.append (Walk.cons d (.nil _))
    have h₀ : v.deg+((Walk.cons d (w.append s)).deg)+u.deg+r+1=n := h
    have h₁ : v'.deg+(w.append s).deg+u.deg+r+1=n := by
      dsimp only [v']
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]
      rw [Walk.deg_cons,Walk.deg_append w s] at h₀
      omega
    have h₂ : (v'.append w).deg+s.deg+u.deg+r+1=n := by
      rw [Walk.deg_append]
      rw [Walk.deg_append w s] at h₁
      omega
    have hW : v'.append w=v.append (Walk.cons d w) :=
      rawKellerPairWalk_append_assoc21 v (Walk.cons d (.nil _)) w
    have h₃ : (v.append (Walk.cons d w)).deg+s.deg+u.deg+r+1=n := by
      rw [← hW]
      exact h₂
    calc
      _ = ((rawKellerWalkPrefixPurePairRows21 f v (Walk.cons d (w.append s)) u h₀).drop 1).drop
          (nativeHochLength31 (nativeHochShapeOf31 w)) :=
        rawKellerPairList_drop_addOne21 _ _
      _ = (rawKellerWalkPrefixPurePairRows21 f v' (w.append s) u h₁).drop
          (nativeHochLength31 (nativeHochShapeOf31 w)) :=
        congrArg (List.drop (nativeHochLength31 (nativeHochShapeOf31 w)))
          (rawKellerPairRows_drop_one21 f v d (w.append s) u h₀)
      _ = rawKellerWalkPrefixPurePairRows21 f (v'.append w) s u h₂ := ih v' h₁
      _ = _ := rawKellerPairRows_processed_congr21 f (v'.append w) (v.append (Walk.cons d w)) s u h₂ h₃ hW

#print axioms rawKellerWalkPrefixPurePairRows_drop_append21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
