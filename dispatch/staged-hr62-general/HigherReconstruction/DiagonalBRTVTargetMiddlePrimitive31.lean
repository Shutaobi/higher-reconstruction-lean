import HigherReconstruction.DiagonalBRTVTargetUnitPrimitiveChoice31

/-!
A marked middle object with an actual epsilon gives an explicit
boundary for a composite of two closed morphisms through that label.
The degrees name the original Table's signed Leibniz convention.
-/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O)
variable {a b c : O}

theorem targetMiddlePrimitive_d31 {p q n : ℤ} (e : p+q=n)
    (g : (T.hom b c).X p) (f : (T.hom a b).X (q+1))
    (hg : (T.hom b c).d p g = 0) (hf : (T.hom a b).d (q+1) f = 0)
    (h : (T.hom b b).X (-1)) (dh : (T.hom b b).d (-1) h = T.id b) :
    (T.hom a c).d n (T.m e g (T.m (a:=a) (b:=b) (c:=b)
      (show (-1:ℤ)+(q+1)=q by omega) h f)) =
      DiagonalWeights.twist p (T.m (show p+(q+1)=n+1 by omega) g f) := by
  have he := targetUnitPrimitive_left_boundary31 T h dh q f hf
  rw [T.leibniz, hg, map_zero, LinearMap.zero_apply, zero_add, he]

theorem targetMiddlePrimitive_boundary31 {p q n : ℤ} (e : p+q=n)
    (g : (T.hom b c).X p) (f : (T.hom a b).X (q+1))
    (hg : (T.hom b c).d p g = 0) (hf : (T.hom a b).d (q+1) f = 0)
    (h : (T.hom b b).X (-1)) (dh : (T.hom b b).d (-1) h = T.id b) :
    (T.hom a c).d n (DiagonalWeights.twist p (T.m e g (T.m (a:=a) (b:=b) (c:=b)
      (show (-1:ℤ)+(q+1)=q by omega) h f))) =
      T.m (show p+(q+1)=n+1 by omega) g f := by
  have he := targetMiddlePrimitive_d31 T e g f hg hf h dh
  by_cases hp : p % 2 = 0
  · simpa only [DiagonalWeights.twist, hp, if_true] using he
  · simp only [DiagonalWeights.twist, hp, if_false] at he ⊢
    rw [map_neg, he, neg_neg]

#print axioms targetMiddlePrimitive_d31
#print axioms targetMiddlePrimitive_boundary31
end HigherReconstruction.PointRecovery.Morita
end
