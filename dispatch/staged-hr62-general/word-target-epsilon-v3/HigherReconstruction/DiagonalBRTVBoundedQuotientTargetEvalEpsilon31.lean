import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalLeftEpsilon31

/-!
Read the actual named epsilon in the target by the already checked
arbitrary-tail left-epsilon formula, followed by the two right unit laws.
This avoids elaborating a fresh copy of the dependent head of epsilon.
The result still reads the precise original two identity factors.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open PointRecovery.Morita (Table)

universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)

private theorem targetEpsilonResultCast31 {a : O} {p q n t : ℤ}
    (e : p+q=n) (e' : n=t) (x : (T.hom a a).X p) (y : (T.hom a a).X q) :
    cast (congrArg (T.hom a a).X e') (T.m e x y) = T.m (e.trans e') x y := by
  cases e'
  rfl

theorem wordTargetEval31_epsilon_readback (X : BoundedCoh R) (hX : K X)
    (hId : G.onZero X X 0 (ULift.up (idHom X)) = T.id (obj X)) :
    wordTargetEval31 k K G X X (-1) (wordIn k K (A:=X) (B:=X) 1 (-1)
      (onePure k K (A:=X) (B:=X) (-1)
        ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (0:ℤ)) (idHom X) (idHom X))) =
      G.eps X hX := by
  let w := epsilonWord31 k K X hX
  let z := zeroWord k K (idHom X)
  let e : (-1:ℤ)+0 = -1 := add_zero (-1)
  let e₁ : (-1:ℤ)+0 = 0+(-1) := add_comm (-1) 0
  let e₂ : (0:ℤ)+(-1) = -1 := (add_comm 0 (-1)).trans e
  have hz : wordTargetEval31 k K G X X 0 z = T.id (obj X) :=
    (wordTargetEval31_zeroWord k K G X X 0 (idHom X)).trans hId
  have hn : nativeWordTableM31 k K e w z = w :=
    ((nativeWordTable31 k K).unit w).2
  calc
    _ = wordTargetEval31 k K G X X (-1) (nativeWordTableM31 k K e w z) :=
      congrArg (wordTargetEval31 k K G X X (-1)) hn.symm
    _ = cast (congrArg (T.hom (obj X) (obj X)).X e₂)
          (wordTargetEval31 k K G X X (0+(-1)) (concatWord31 k K 0 (-1) w z)) :=
      wordTargetEval_nativeM_transport31 k K G e w z
    _ = cast (congrArg (T.hom (obj X) (obj X)).X e₂)
          (T.m e₁ (G.eps X hX) (T.id (obj X))) := by
      rw [wordTargetEval_leftEpsilon31 k K G hX hId 0 z, hz]
    _ = T.m e (G.eps X hX) (T.id (obj X)) :=
      targetEpsilonResultCast31 (k:=k) (T:=T) e₁ e₂ (G.eps X hX) (T.id (obj X))
    _ = _ := (T.unit (G.eps X hX)).2

#print axioms wordTargetEval31_epsilon_readback
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
