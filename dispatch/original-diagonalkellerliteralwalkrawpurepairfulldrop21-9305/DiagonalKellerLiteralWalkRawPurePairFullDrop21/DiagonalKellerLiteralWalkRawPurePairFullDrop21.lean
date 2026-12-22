import HigherReconstruction.DiagonalKellerLiteralWalkRawPurePairDrop21

/-! The original full scan is its prefix scan with the literal
empty remaining word. Consequently an arbitrary processed B
prefix is skipped in the exact old pure-collapse list, without
treating the old final exterior as an internal merge. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x a b c : S} {p r n : ℤ}

private theorem rawKellerPairSuffix_right_nil21 (w : Walk L x c) :
    w.append (Walk.nil x)=w := by
  induction w with
  | nil => rfl
  | cons d w ih => exact congrArg (Walk.cons d) ih

private theorem rawKellerPairSuffix_head_congr21 (f : TermsAt L r)
    (v : Walk L c b) (d : (L.hom a c).X p) (u u' : Walk L x a)
    (h : v.deg+(p-1+u.deg)+r+1=n) (h' : v.deg+(p-1+u'.deg)+r+1=n) (E : u=u') :
    (inside f v d u h, following f v d u h) = (inside f v d u' h', following f v d u' h') := by
  cases E
  rfl

private theorem rawKellerWalkScanFaces_prefix_nil21 (f : TermsAt L r) (u : Walk L x c) :
    ∀ (v : Walk L c b) (h : v.deg+u.deg+r+1=n),
      rawKellerWalkScanFaces21 f v u h = rawKellerWalkScanPrefixFaces21 f v u (Walk.nil x)
        (by simpa only [Walk.deg_nil,add_zero] using h) := by
  induction u with
  | nil =>
    intro v h
    rfl
  | @cons a c p d u ih =>
    intro v h
    let v' := v.append (Walk.cons d (.nil a))
    have h₀ : v.deg+(p-1+u.deg)+r+1=n := h
    have h₁ : v.deg+(p-1+(u.append (.nil x)).deg)+r+1=n := by
      rw [rawKellerPairSuffix_right_nil21 u]
      exact h₀
    have hTail : v'.deg+u.deg+r+1=n := by
      dsimp only [v']
      simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]
      omega
    have hHead := rawKellerPairSuffix_head_congr21 f v d u (u.append (.nil x)) h₀ h₁
      (rawKellerPairSuffix_right_nil21 u).symm
    exact congrArg₂ (fun (ab : (L.hom x b).X n × (L.hom x b).X n)
      (t : List ((L.hom x b).X n)) => ab.1 :: ab.2 :: t) hHead (ih v' hTail)

theorem rawKellerWalkPurePairRows_prefix_nil21 (f : TermsAt L r)
    (v : Walk L c b) (u : Walk L x c) (h : v.deg+u.deg+r+1=n) :
    rawKellerWalkPurePairRows21 f v u h = rawKellerWalkPrefixPurePairRows21 f v u (Walk.nil x)
      (by simpa only [Walk.deg_nil,add_zero] using h) := by
  unfold rawKellerWalkPurePairRows21 rawKellerWalkPrefixPurePairRows21
  rw [rawKellerWalkScanFaces_prefix_nil21]

theorem rawKellerWalkPurePairRows_drop_append21 (f : TermsAt L r)
    (v : Walk L c b) (w : Walk L a c) (u : Walk L x a) (h : v.deg+(w.append u).deg+r+1=n) :
    (rawKellerWalkPurePairRows21 f v (w.append u) h).drop (nativeHochLength31 (nativeHochShapeOf31 w)) =
      rawKellerWalkPurePairRows21 f (v.append w) u (by rw [Walk.deg_append]; rw [Walk.deg_append] at h; omega) := by
  let i := nativeHochLength31 (nativeHochShapeOf31 w)
  have h₀ : v.deg+(w.append u).deg+(Walk.nil (L:=L) x).deg+r+1=n :=
    by simpa only [Walk.deg_nil,add_zero] using h
  have h₁ : (v.append w).deg+u.deg+r+1=n := by
    rw [Walk.deg_append]
    rw [Walk.deg_append] at h
    omega
  have h₂ : (v.append w).deg+u.deg+(Walk.nil (L:=L) x).deg+r+1=n :=
    by simpa only [Walk.deg_nil,add_zero] using h₁
  calc
    _ = (rawKellerWalkPrefixPurePairRows21 f v (w.append u) (Walk.nil x) h₀).drop i :=
      congrArg (List.drop i) (rawKellerWalkPurePairRows_prefix_nil21 f v (w.append u) h)
    _ = rawKellerWalkPrefixPurePairRows21 f (v.append w) u (Walk.nil x) h₂ :=
      rawKellerWalkPrefixPurePairRows_drop_append21 f w u (.nil x) v h₀
    _ = _ := (rawKellerWalkPurePairRows_prefix_nil21 f (v.append w) u h₁).symm

#print axioms rawKellerWalkPurePairRows_prefix_nil21
#print axioms rawKellerWalkPurePairRows_drop_append21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
