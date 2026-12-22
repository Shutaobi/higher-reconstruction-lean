import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureOuterRead21

/-! The A- and B-module boundary terms of the independent Hom-bar
differential. The external bar factors are evaluated at their units.
On the left, graded left-linearity of c contributes (-1)^(q*p)
and the Hom boundary contributes -(-1)^q. On the right, the local
right outer boundary has a minus, cancelling the Hom minus; the
preceding degree includes the unsuspended P_F. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

def nativeKellerMixedLeftOuterHomTerm21 {a a' : S} {b : T} {p s n : ℤ}
    (q : ℤ) (e : p+s=n) (x : (L.hom a a').X p) (c : (M.hom b (F.obj a)).X s) :
    (M.hom b (F.obj a')).X n :=
  -twist (q+q*p) (M.m (a:=b) (b:=F.obj a) (c:=F.obj a') e (F.push a a' p x) c)

def nativeKellerMixedRightOuterHomTerm21 {a : S} {b₀ b₁ : T} {p s n : ℤ}
    (d q : ℤ) (e : s+p=n) (c : (M.hom b₁ (F.obj a)).X s) (y : (M.hom b₀ b₁).X p) :
    (M.hom b₀ (F.obj a)).X n :=
  twist (q+d) (M.m (a:=b₀) (b:=b₁) (c:=F.obj a) e c y)

private theorem nativeKellerOuterTwistNeg21 {V : Type h} [AddCommGroup V] (i : ℤ) (Z : V) :
    twist i (-Z) = -twist i Z := by
  unfold twist
  split <;> rfl

private theorem nativeKellerLeftOuterParity21 (d p q : ℤ) :
    ((p-1+d)+(q+1)*(p-1))%2=(q+q*p+d)%2 := by
  rw [add_mul,mul_sub,mul_one,one_mul]
  omega

theorem literalMixedGraphKellerLeftOuter21 {a a₁ a₂ : S} {b₀ b : T} {p m q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (x : (L.hom a₁ a₂).X p)
    (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X m) (u : Walk M b₀ b)
    (h : p-1+(literalMixedGraphWalk21 F v z u).deg+(q+1)+1=n) :
    twist (p-1+v.deg) (-front (n:=n) f (literalMixedGraphWalk21 F (Walk.cons x v) z u) h) =
      nativeKellerMixedLeftOuterHomTerm21 F q
        (show p+((literalMixedGraphWalk21 F v z u).deg+(q+1))=n by omega) x
        (twist v.deg (f (literalMixedGraphWalk21 F v z u) rfl)) := by
  let W := literalMixedGraphWalk21 F v z u
  have hh : p-1+W.deg+(q+1)+1=n := h
  have he : p+(W.deg+(q+1))=n := by omega
  let Y : (M.hom b₀ (F.obj a₁)).X (W.deg+(q+1)) := f W rfl
  let P : (M.hom b₀ (F.obj a₁)).X (W.deg+(q+1)) →ₗ[k] (M.hom b₀ (F.obj a₂)).X n :=
    M.m (a:=b₀) (b:=F.obj a₁) (c:=F.obj a₂) he (F.push a₁ a₂ p x)
  have hf : front (n:=n) f (literalMixedGraphWalk21 F (Walk.cons x v) z u) h =
      twist ((q+1)*(p-1)) (P Y) :=
    literalMixedGraph_frontPureA21 F f x v z u h
  calc
    _ = twist (p-1+v.deg) (-twist ((q+1)*(p-1)) (P Y)) :=
      congrArg (fun X : (M.hom b₀ (F.obj a₂)).X n => twist (p-1+v.deg) (-X)) hf
    _ = -twist ((p-1+v.deg)+(q+1)*(p-1)) (P Y) := by
      rw [nativeKellerOuterTwistNeg21,← DiagonalRight.twist_sum]
    _ = -twist (q+q*p+v.deg) (P Y) := by
      unfold twist
      rw [nativeKellerLeftOuterParity21]
    _ = -twist (q+q*p) (P (twist v.deg Y)) := by
      rw [DiagonalRight.twist_sum,twist_map P]
    _ = _ := rfl

theorem literalMixedGraphKellerRightOuter21 {a a₁ : S} {b₀ b₁ b : T} {p m q n : ℤ}
    (f : TermsAt (glue F) (q+1)) (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X m)
    (u : Walk M b₁ b) (y : (M.hom b₀ b₁).X p)
    (h : (literalMixedGraphWalk21 F v z u).deg+(p-1+0)+(q+1)+1=n) :
    twist v.deg (-finalFace (n:=n) f (literalMixedGraphWalk21 F v z u) ((right F).push b₀ b₁ p y) h) =
      nativeKellerMixedRightOuterHomTerm21 F (v.deg+(m+u.deg)) q
        (show ((literalMixedGraphWalk21 F v z u).deg+(q+1))+p=n by omega)
        (twist v.deg (f (literalMixedGraphWalk21 F v z u) rfl)) y := by
  let W := literalMixedGraphWalk21 F v z u
  have hh : W.deg+(p-1+0)+(q+1)+1=n := h
  have he : (W.deg+(q+1))+p=n := by omega
  let Y : (M.hom b₁ (F.obj a₁)).X (W.deg+(q+1)) := f W rfl
  let R : (M.hom b₁ (F.obj a₁)).X (W.deg+(q+1)) →ₗ[k] (M.hom b₀ (F.obj a₁)).X n :=
    (M.m (a:=b₀) (b:=b₁) (c:=F.obj a₁) he).flip y
  have hf : finalFace (n:=n) f W ((right F).push b₀ b₁ p y) h =
      -twist (W.deg+(q+1)) (R Y) :=
    literalMixedGraph_finalPureB21 F f v z u y h
  have hd : W.deg+(q+1)=q+(v.deg+(m+u.deg)) := by
    calc
      _ = (v.deg+(m-1+u.deg))+(q+1) :=
        congrArg (fun d : ℤ => d+(q+1)) (literalMixedGraphWalk_degree21 F v z u)
      _ = _ := by omega
  calc
    _ = twist v.deg (twist (W.deg+(q+1)) (R Y)) :=
      (congrArg (fun X : (M.hom b₀ (F.obj a₁)).X n => twist v.deg (-X)) hf).trans
        (congrArg (twist v.deg) (neg_neg _))
    _ = twist (v.deg+(W.deg+(q+1))) (R Y) := (DiagonalRight.twist_sum _ _ _).symm
    _ = twist ((q+(v.deg+(m+u.deg)))+v.deg) (R Y) :=
      congrArg (fun i : ℤ => twist i (R Y)) (by omega)
    _ = twist (q+(v.deg+(m+u.deg))) (R (twist v.deg Y)) := by
      rw [DiagonalRight.twist_sum,twist_map R]
    _ = _ := rfl

#print axioms literalMixedGraphKellerLeftOuter21
#print axioms literalMixedGraphKellerRightOuter21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
