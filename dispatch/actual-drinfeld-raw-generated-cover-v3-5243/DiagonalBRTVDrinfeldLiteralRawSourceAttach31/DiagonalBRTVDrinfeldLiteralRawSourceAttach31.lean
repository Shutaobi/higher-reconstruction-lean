import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordBasicRead31

/-! Attach an actual source morphism to the head of a raw word, contracting
the seam with the original source multiplication, not with a new relation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

private theorem literalRawAssocAt31 (T : Table.{u,u+1,u+1} k X)
    {A B C D : X} {p q r n m s : ℤ}
    (e : p+q=n) (h : n+r=m) (j : q+r=s) (d : p+s=m)
    (x : (T.hom C D).X p) (y : (T.hom B C).X q) (z : (T.hom A B).X r) :
    T.m h (T.m e x y) z = T.m d x (T.m j y z) := by
  subst s
  exact T.assoc e h x y z

theorem literalRawSource_mul_pure31 (n : ℕ) {A B C : X} {p q m : ℤ}
    (e : p+q=m) (i : literalRawStepIdx31 Acy) (f : (L.hom B C).X p)
    (x : (L.hom i.1.val B).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    Q.literalRawBlockEval31 (n+1) A C m
      (literalRawBlockPureIn31 n A C m i
        (L.m (show p+(q+1-i.2)=m+1-i.2 by omega) f x) y) =
    Q.dg.m e ((Q.ingress.map B C).app p f)
      (Q.literalRawBlockEval31 (n+1) A B q (literalRawBlockPureIn31 n A B q i x y)) := by
  simp only [literalRawBlockPureIn31,literalRawBlockEval_pure31,Q.ingress.comp]
  exact literalRawAssocAt31 Q.dg (show p+(q+1-i.2)=m+1-i.2 by omega)
    (show (m+1-i.2)+(-1+i.2)=m by omega)
    (show (q+1-i.2)+(-1+i.2)=q by omega) e ((Q.ingress.map B C).app p f)
    ((Q.ingress.map i.1.val B).app (q+1-i.2) x)
    (Q.dg.m rfl (Q.epsilon i.1.val i.1.property) (Q.literalRawBlockEval31 n A i.1.val i.2 y))

theorem literalRawSource_mul_block_mem31 (n : ℕ) {A B C : X} {p q m : ℤ}
    (e : p+q=m) (f : (L.hom B C).X p)
    (x : (literalRawBlock31 L Acy n A B q).V) :
    Q.dg.m e ((Q.ingress.map B C).app p f) (Q.literalRawBlockEval31 n A B q x) ∈
      (LinearMap.range (Q.literalRawWordEval31 A C m)) := by
  classical
  cases n with
  | zero =>
    refine ⟨literalRawWordIn31 A C m 0 (L.m e f x), ?_⟩
    exact (Q.literalRawWordEval_in31 A C m 0 (L.m e f x)).trans (Q.ingress.comp e f x)
  | succ n =>
    change (⨁ i : literalRawStepIdx31 Acy, literalRawBlockCell31 L Acy n A B q i) at x
    let F := (Q.dg.m e ((Q.ingress.map B C).app p f)).comp (Q.literalRawBlockEval31 (n+1) A B q)
    let R := (LinearMap.range (Q.literalRawWordEval31 A C m))
    change F x ∈ R
    have hz : F 0 ∈ R := by rw [map_zero]; exact R.zero_mem
    have ha : ∀ a b, F a ∈ R → F b ∈ R → F (a+b) ∈ R := by
      intro a b ha hb
      rw [map_add]
      exact R.add_mem ha hb
    refine DirectSum.induction_on x hz ?_ ha
    intro i z
    let J := DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i
    change F (J z) ∈ R
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact hz
    | tmul a b =>
      change Q.dg.m e ((Q.ingress.map B C).app p f)
        (Q.literalRawBlockEval31 (n+1) A B q (literalRawBlockPureIn31 n A B q i a b)) ∈ R
      let w := literalRawBlockPureIn31 n A C m i (L.m (show p+(q+1-i.2)=m+1-i.2 by omega) f a) b
      exact ⟨literalRawWordIn31 A C m (n+1) w,
        (Q.literalRawWordEval_in31 A C m (n+1) w).trans (Q.literalRawSource_mul_pure31 n e i f a b)⟩
    | add a b ha hb =>
      rw [map_add]
      exact ‹∀ a b, F a ∈ R → F b ∈ R → F (a+b) ∈ R› _ _ ha hb

#print axioms literalRawSource_mul_pure31
#print axioms literalRawSource_mul_block_mem31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
