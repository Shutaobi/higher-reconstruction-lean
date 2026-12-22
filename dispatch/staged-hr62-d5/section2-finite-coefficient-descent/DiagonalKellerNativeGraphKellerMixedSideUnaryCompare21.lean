import HigherReconstruction.DiagonalKellerNativeHochBarSideUnary21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureUnaryRead21

/-! Compare the exact original negative inside terms at the two
pure sides, with ordinary Hom differential −(−1)^q followed by the
independent suspended unary slot. The middle is not suspended in
the Keller sign, and the A-phase is evaluated before/after the
selected actual degree change, rather than held constant. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

private theorem nativeKellerBarSideUnary_twistNeg21 {V : Type h} [AddCommGroup V] (i : ℤ) (Z : V) :
    twist i (-Z) = -twist i Z := by
  unfold twist
  split <;> rfl

private theorem nativeKellerBarSideUnary_phase21 {V : Type h} [AddCommGroup V]
    (d₀ a q d e : ℤ) (hs : d₀+a=q+(d+e)) (Z : V) :
    twist d₀ (twist a Z) = twist q (twist d (twist e Z)) := by
  calc
    _ = twist (d₀+a) Z := (DiagonalRight.twist_sum d₀ a Z).symm
    _ = twist (q+(d+e)) Z := congrArg (fun i : ℤ => twist i Z) hs
    _ = _ := (DiagonalRight.twist_sum q (d+e) Z).trans
      (congrArg (twist q) (DiagonalRight.twist_sum d e Z))

private theorem nativeKellerBarSideUnary_homSigns21 {U V : Type h} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (C : U →ₗ[k] V) (d q e : ℤ) (x : U) (Z : V)
    (hr : C x = twist e Z) :
    -twist q (C (-twist d x)) = twist q (twist d (twist e Z)) := by
  rw [map_neg,twist_map C,hr,nativeKellerBarSideUnary_twistNeg21,neg_neg]

theorem literalMixedGraphKellerPrefixUnary21 {c a₀ a₁ a₂ : S} {b₀ b : T} {p m q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a₁ a₂) (x : (L.hom a₀ a₁).X p)
    (w : Walk L c a₀) (z : (M.hom b (F.obj c)).X m) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(literalMixedGraphWalk21 F w z u).deg)+(q+1)+1=n)
    (C : (L.hom a₀ a₁).X (p+1) →ₗ[k] (M.hom b₀ (F.obj a₂)).X n)
    (read : ∀ dx : (L.hom a₀ a₁).X (p+1),
      C dx = twist (v.deg+(p+1-1+w.deg))
        (f (literalMixedGraphWalk21 F (v.append (Walk.cons dx w)) z u) (n:=n)
          (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
              rw [Walk.deg_map,literalMixedGraphWalk_degree21] at h; omega))) :
    twist (v.append (Walk.cons x w)).deg
      (-inside f (v.map (left F)) ((left F).push a₀ a₁ p x) (literalMixedGraphWalk21 F w z u) h) =
      -twist q (C (nativeKellerBarSideSlotD21 L v.deg p x)) := by
  let dx : (L.hom a₀ a₁).X (p+1) := (L.hom a₀ a₁).d p x
  let Z : (M.hom b₀ (F.obj a₂)).X n :=
    f (literalMixedGraphWalk21 F (v.append (Walk.cons dx w)) z u) (n:=n)
      (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
          rw [Walk.deg_map,literalMixedGraphWalk_degree21] at h; omega)
  have hi : inside f (v.map (left F)) ((left F).push a₀ a₁ p x) (literalMixedGraphWalk21 F w z u) h =
      -twist (v.deg+(q+1)) Z := literalMixedGraph_insidePureA21 F f v x w z u h
  have hr : C dx = twist (v.deg+(p+1-1+w.deg)) Z := read dx
  rw [Walk.deg_append,Walk.deg_cons]
  calc
    _ = twist (v.deg+(p-1+w.deg)) (twist (v.deg+(q+1)) Z) :=
      (congrArg (fun X : (M.hom b₀ (F.obj a₂)).X n => twist (v.deg+(p-1+w.deg)) (-X)) hi).trans
        (congrArg (twist (v.deg+(p-1+w.deg))) (neg_neg _))
    _ = twist q (twist v.deg (twist (v.deg+(p+1-1+w.deg)) Z)) :=
      nativeKellerBarSideUnary_phase21 _ _ _ _ _ (by omega) Z
    _ = _ := by
      rw [nativeKellerBarSideSlotD_apply21]
      exact (nativeKellerBarSideUnary_homSigns21 C v.deg q _ dx Z hr).symm

theorem literalMixedGraphKellerSuffixUnary21 {a a₁ : S} {b b₀ b₁ b₂ : T} {p m q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a a₁) (z : (M.hom b₂ (F.obj a)).X m)
    (w : Walk M b₁ b₂) (x : (M.hom b₀ b₁).X p) (u : Walk M b b₀)
    (h : (literalMixedGraphWalk21 F v z w).deg+(p-1+(u.map (right F)).deg)+(q+1)+1=n)
    (C : (M.hom b₀ b₁).X (p+1) →ₗ[k] (M.hom b (F.obj a₁)).X n)
    (read : ∀ dx : (M.hom b₀ b₁).X (p+1),
      C dx = twist v.deg
        (f (literalMixedGraphWalk21 F v z (w.append (Walk.cons dx u))) (n:=n)
          (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
              rw [literalMixedGraphWalk_degree21,Walk.deg_map] at h; omega))) :
    twist v.deg (-inside f (literalMixedGraphWalk21 F v z w)
        ((right F).push b₀ b₁ p x) (u.map (right F)) h) =
      -twist q (C (nativeKellerBarSideSlotD21 M (v.deg+m+w.deg) p x)) := by
  let dx : (M.hom b₀ b₁).X (p+1) := (M.hom b₀ b₁).d p x
  let Z : (M.hom b (F.obj a₁)).X n :=
    f (literalMixedGraphWalk21 F v z (w.append (Walk.cons dx u))) (n:=n)
      (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
          rw [literalMixedGraphWalk_degree21,Walk.deg_map] at h; omega)
  have hi : inside f (literalMixedGraphWalk21 F v z w)
      ((right F).push b₀ b₁ p x) (u.map (right F)) h =
      -twist ((v.deg+(m-1+w.deg))+(q+1)) Z := literalMixedGraph_insidePureB21 F f v z w x u h
  have hr : C dx = twist v.deg Z := read dx
  calc
    _ = twist v.deg (twist ((v.deg+(m-1+w.deg))+(q+1)) Z) :=
      (congrArg (fun X : (M.hom b (F.obj a₁)).X n => twist v.deg (-X)) hi).trans
        (congrArg (twist v.deg) (neg_neg _))
    _ = twist q (twist (v.deg+m+w.deg) (twist v.deg Z)) :=
      nativeKellerBarSideUnary_phase21 _ _ _ _ _ (by omega) Z
    _ = _ := by
      rw [nativeKellerBarSideSlotD_apply21]
      exact (nativeKellerBarSideUnary_homSigns21 C (v.deg+m+w.deg) q v.deg dx Z hr).symm

#print axioms literalMixedGraphKellerPrefixUnary21
#print axioms literalMixedGraphKellerSuffixUnary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
