import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalTransport31

/-! Actual arbitrary finite-support words under left concatenation by
the named source epsilon. Evaluating the inserted zero-word identity
uses one exact unit law for the supplied target table. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open PointRecovery.Morita (Table)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem wordTargetOnZero_regrade31 {A B : BoundedCoh R} {p q : ℤ}
    (e : p=q) (f : Homogeneous A B p) :
    G.onZero A B q (ULift.up (regrade e f)) =
      cast (congrArg (T.hom (obj A) (obj B)).X e) (G.onZero A B p (ULift.up f)) := by
  cases e
  exact congrArg (fun m => G.onZero A B p (ULift.up m)) (regrade_refl_word f)

private theorem targetLeftUnitCast31 {a b : O} {r s t : ℤ}
    (e₀ : 0=r) (e : r+s=t) (es : s=t)
    (x : (T.hom a b).X s) :
    T.m (a:=a) (b:=b) (c:=b) e (cast (congrArg (T.hom b b).X e₀) (T.id b)) x =
      cast (congrArg (T.hom a b).X es) x := by
  cases e₀
  cases es
  exact (T.unit x).1

private theorem targetMultOutputCast31 {a b c : O} {p q n t : ℤ}
    (e : p+q=n) (e' : n=t) (x : (T.hom b c).X p) (y : (T.hom a b).X q) :
    cast (congrArg (T.hom a c).X e') (T.m e x y) = T.m (e.trans e') x y := by
  cases e'
  rfl

theorem wordTargetEval_leftEpsilon_wordIn31 {A X : BoundedCoh R} (hX : K X)
    (hId : G.onZero X X 0 (ULift.up (idHom X)) = T.id (obj X))
    (n : ℕ) (p : ℤ) (v : (block k K A n X p : Type (u+1))) :
    wordTargetEval31 k K G A X (p+(-1))
      (concatWord31 k K (A:=A) (B:=X) (C:=X) p (-1)
        (epsilonWord31 k K X hX) (wordIn k K n p v)) =
    T.m (a:=obj A) (b:=obj X) (c:=obj X) (show (-1:ℤ)+p=p+(-1) by omega)
      (G.eps X hX) (wordTargetEval31 k K G A X p (wordIn k K n p v)) := by
  let e₀ : (0:ℤ)=(p+(-1))+1-p := by omega
  let e : ((p+(-1))+1-p)+(p-1)=p+(-1) := by omega
  let es : p-1=p+(-1) := by omega
  rw [nativeEpsilonWord31_concat_wordIn k K (A:=A) (X:=X) hX n p v]
  rw [wordTargetEval31_layerIn k K G A X n (p+(-1)) (⟨X,hX⟩,p) (regrade e₀ (idHom X)) v]
  rw [wordTargetOnZero_regrade31 k K G e₀ (idHom X),hId]
  let tail := wordTargetEval31 k K G A X p (wordIn k K n p v)
  let ei : (-1:ℤ)+p=p-1 := by omega
  exact (targetLeftUnitCast31 (k:=k) (T:=T) (a:=obj A) (b:=obj X) e₀ e es
    (T.m (a:=obj A) (b:=obj X) (c:=obj X) ei (G.eps X hX) tail)).trans
    (targetMultOutputCast31 (k:=k) (T:=T) ei es (G.eps X hX) tail)

theorem wordTargetEval_leftEpsilon31 {A X : BoundedCoh R} (hX : K X)
    (hId : G.onZero X X 0 (ULift.up (idHom X)) = T.id (obj X))
    (p : ℤ) (w : Word k K A X p) :
    wordTargetEval31 k K G A X (p+(-1))
      (concatWord31 k K (A:=A) (B:=X) (C:=X) p (-1) (epsilonWord31 k K X hX) w) =
    T.m (a:=obj A) (b:=obj X) (c:=obj X) (show (-1:ℤ)+p=p+(-1) by omega)
      (G.eps X hX) (wordTargetEval31 k K G A X p w) := by
  let L := (wordTargetEval31 k K G A X (p+(-1))).comp
    (concatWord31 k K (A:=A) (B:=X) (C:=X) p (-1) (epsilonWord31 k K X hX))
  let M := (T.m (a:=obj A) (b:=obj X) (c:=obj X) (show (-1:ℤ)+p=p+(-1) by omega)
    (G.eps X hX)).comp (wordTargetEval31 k K G A X p)
  have h : L = M := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K A n X p : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro v
    exact wordTargetEval_leftEpsilon_wordIn31 k K G hX hId n p v
  exact LinearMap.congr_fun h w

#print axioms wordTargetOnZero_regrade31
#print axioms wordTargetEval_leftEpsilon_wordIn31
#print axioms wordTargetEval_leftEpsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
