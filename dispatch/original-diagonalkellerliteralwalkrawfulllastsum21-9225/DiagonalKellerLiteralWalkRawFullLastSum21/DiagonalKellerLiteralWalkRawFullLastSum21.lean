import HigherReconstruction.DiagonalKellerLiteralWalkRawPrefixLastSum21

/-! The proof-only full suffix counterpart of the original scan
split. The empty trailing Walk is literal. Its last following is
the actual finalFace, not an extra internal B merge. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w h
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {V : Type h} [AddCommMonoid V]

private theorem rawKellerFullLastSum_rightNil21 {a b : S} (w : Walk L a b) :
    w.append (.nil a)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Walk.cons a) ih

private theorem rawKellerFullLastSum_headCongr21 {a b c d : S} {p r n : ℤ}
    (f : TermsAt L r) (v : Walk L c d) (a₀ : (L.hom b c).X p) (u u' : Walk L a b)
    (h : v.deg+(p-1+u.deg)+r+1=n) (h' : v.deg+(p-1+u'.deg)+r+1=n) (e : u=u') :
    (inside f v a₀ u h,following f v a₀ u h) =
      (inside f v a₀ u' h',following f v a₀ u' h') := by
  cases e
  rfl

private theorem rawKellerFullLastSum_prefix_nil21 {x y z : S} {r n : ℤ} (f : TermsAt L r)
    (u : Walk L x y) : ∀ (v : Walk L y z) (h : v.deg+u.deg+r+1=n),
      rawKellerWalkScanFaces21 f v u h = rawKellerWalkScanPrefixFaces21 f v u (.nil x)
        (by simpa only [Walk.deg_nil,add_zero] using h) := by
  induction u with
  | nil =>
    intro v h
    rfl
  | @cons a b p a₀ u ih =>
    intro v h
    let v' := v.append (Walk.cons a₀ (.nil a))
    have h₀ : v.deg+(p-1+u.deg)+r+1=n := h
    have h₁ : v.deg+(p-1+(u.append (.nil x)).deg)+r+1=n := by
      rw [rawKellerFullLastSum_rightNil21]
      exact h₀
    have h₂ : v'.deg+u.deg+r+1=n := by
      dsimp only [v']
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]
      omega
    have hHead := rawKellerFullLastSum_headCongr21 f v a₀ u (u.append (.nil x)) h₀ h₁
      (rawKellerFullLastSum_rightNil21 u).symm
    exact congrArg₂ (fun (ab : (L.hom x z).X n × (L.hom x z).X n)
      (t : List ((L.hom x z).X n)) => ab.1 :: ab.2 :: t) hHead (ih v' h₂)

theorem rawKellerWalkScanFaces_append_last_map_sum21 {x a b c : S} {p r n : ℤ}
    (f : TermsAt L r) (g : (L.hom x c).X n → V)
    (v : Walk L b c) (w : Walk L a b) (a₀ : (L.hom x a).X p)
    (h : v.deg+(w.append (Walk.cons a₀ (.nil x))).deg+r+1=n) :
    let W := w.append (Walk.cons a₀ (.nil x))
    let e : (v.append w).deg+(p-1+0)+r+1=n := by
      rw [Walk.deg_append]
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil] at h
      omega
    ((rawKellerWalkScanFaces21 f v W h).map g).sum =
      ((rawKellerWalkUnaryRows21 f v W h).map g).sum+
        ((rawKellerWalkPurePairRows21 f v W h).map g).sum+
        g (finalFace f (v.append w) a₀ e) := by
  intro W e
  let u := Walk.nil (L:=L) x
  have h₀ : v.deg+W.deg+u.deg+r+1=n := by simpa only [u,Walk.deg_nil,add_zero] using h
  have hScan : rawKellerWalkScanFaces21 f v W h=rawKellerWalkScanPrefixFaces21 f v W u h₀ :=
    rawKellerFullLastSum_prefix_nil21 f W v h
  have hU : rawKellerWalkUnaryRows21 f v W h=rawKellerWalkPrefixUnaryRows21 f v W u h₀ := by
    unfold rawKellerWalkUnaryRows21 rawKellerWalkPrefixUnaryRows21
    rw [hScan]
  have hP : rawKellerWalkPurePairRows21 f v W h=rawKellerWalkPrefixPurePairRows21 f v W u h₀ := by
    unfold rawKellerWalkPurePairRows21 rawKellerWalkPrefixPurePairRows21
    rw [hScan]
  rw [hScan,hU,hP]
  exact rawKellerWalkScanPrefixFaces_append_last_map_sum21 f g w a₀ u v h₀

#print axioms rawKellerWalkScanFaces_append_last_map_sum21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
