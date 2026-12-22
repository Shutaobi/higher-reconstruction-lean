import HigherReconstruction.DiagonalKellerLiteralWalkRawFaceRoster21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkRhsSplit21
import HigherReconstruction.DiagonalWalkRawDiff31

/-! The literal old d expanded as output differentiation and a
finite list of original signed graph faces on the same one-P Walk.
Its order is front, A scan, P inside/following, B scan; the final
face stays in the final following position. No independently
defined Keller map occurs in this expansion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} (F : L.Embedding M)

def rawKellerMixedRhsRoster21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r+1=n) :
    List ((M.hom b₀ (F.obj a₁)).X n) := by
  let V := ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n
  let aFront : V := front (L:=glue F) (n:=n) f (literalMixedGraphWalk21 F v z u)
    (by rw [literalMixedGraphWalk21,deg_append,deg_cons]; exact h)
  let aPrefix : List V := rawKellerWalkScanPrefixFaces21 (L:=glue F) (n:=n)
    f (.nil (Sum.inl a₁)) (v.map (left F))
    (Walk.cons z (u.map (right F))) (by simpa only [deg_nil,zero_add,deg_cons] using h)
  let pInside : V := inside (L:=glue F) (n:=n) f (v.map (left F)) z (u.map (right F)) h
  let pFollowing : V := following (L:=glue F) (n:=n) f (v.map (left F)) z (u.map (right F)) h
  let bSuffix : List V := rawKellerWalkScanFaces21 (L:=glue F) (n:=n)
    f ((v.map (left F)).append (Walk.cons z (.nil (Sum.inr b))))
    (u.map (right F)) (by rw [deg_append,deg_cons,deg_nil]; omega)
  exact aFront :: (aPrefix ++ (pInside :: pFollowing :: bSuffix))

theorem rawKellerMixedRhsRoster_sum21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r+1=n) :
    (rawKellerMixedRhsRoster21 F f v z u h).sum =
      rhs (L:=glue F) (n:=n) f (literalMixedGraphWalk21 F v z u)
        (by rw [literalMixedGraphWalk21,deg_append,deg_cons]; exact h) := by
  simp only [rawKellerMixedRhsRoster21,List.sum_cons,List.sum_append,
    rawKellerWalkScanPrefixFaces_sum21,rawKellerWalkScanFaces_sum21]
  rw [literalMixedGraphWalk_inside21]
  simpa only [add_assoc] using (literalMixedGraphWalk_rhs_split21 F f v z u h).symm

private theorem rawKellerTwist_sub21 {V : Type h} [AddCommGroup V] (d : ℤ) (a b : V) :
    twist d (a-b) = twist d a - twist d b := by
  unfold twist
  split <;> abel

private theorem rawKellerTwistNegRosterSum21 {V : Type h} [AddCommGroup V] (d : ℤ) (xs : List V) :
    (xs.map (fun x => twist d (-x))).sum = -twist d xs.sum := by
  have hzero : twist d (0 : V) = 0 := by
    unfold twist
    split <;> simp
  have hneg (x : V) : twist d (-x) = -twist d x := by
    unfold twist
    split <;> rfl
  have hadd (x y : V) : twist d (x+y) = twist d x + twist d y := by
    unfold twist
    split <;> abel
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,hzero,neg_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,hneg x,hadd x xs.sum]
    abel

theorem literalMixedGraph_rawDiff_signedFaces21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (f : RawTerms31 (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r=n) :
    let W := literalMixedGraphWalk21 F v z u
    let hW : W.deg+r=n := by
      simpa only [W,literalMixedGraphWalk21,deg_append,deg_cons] using h
    let hR : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r+1=n+1 := congrArg (·+1) h
    twist v.deg (rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n+1) (by omega)) =
      (M.hom b₀ (F.obj a₁)).d n (twist v.deg (rawCoeff31 f W hW)) +
      ((rawKellerMixedRhsRoster21 F (rawCoeff31 f) v z u hR).map (fun x => twist v.deg (-x))).sum := by
  intro W hW hR
  let V := (M.hom b₀ (F.obj a₁)).X (n+1)
  let D := (M.hom b₀ (F.obj a₁)).d n
  let c : (M.hom b₀ (F.obj a₁)).X n := rawCoeff31 f W hW
  let Y : V := rhs (L:=glue F) (n:=n+1) (rawCoeff31 f) W (congrArg (·+1) hW)
  let R := rawKellerMixedRhsRoster21 F (rawCoeff31 f) v z u hR
  have hS : R.sum=Y := rawKellerMixedRhsRoster_sum21 F (rawCoeff31 f) v z u hR
  have hd : (show V from rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n+1) (by omega)) = D c-Y :=
    rawDiff31_read W hW f
  calc
    _ = twist v.deg (D c-R.sum) :=
      congrArg (twist v.deg) (hd.trans (congrArg (fun X : V => D c-X) hS.symm))
    _ = twist v.deg (D c)-twist v.deg R.sum := rawKellerTwist_sub21 _ _ _
    _ = D (twist v.deg c) + (R.map (fun x => twist v.deg (-x))).sum := by
      rw [twist_map D,rawKellerTwistNegRosterSum21,sub_eq_add_neg]

#print axioms rawKellerMixedRhsRoster_sum21
#print axioms literalMixedGraph_rawDiff_signedFaces21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
