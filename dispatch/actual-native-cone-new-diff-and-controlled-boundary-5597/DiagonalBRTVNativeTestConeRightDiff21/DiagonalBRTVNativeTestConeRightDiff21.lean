import HigherReconstruction.DiagonalBRTVNativeTestConeRightRawAssoc31

/-! The actual right differential law. In the shifted X-column
the sign twist at p+1 becomes minus the same twist at p. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalWeights (twist twist_succ)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z U V : S}

abbrev nativeTestConeDual21 (t : L.Test X Y Z) (A : S) := mappingCone (L.post A t.f)

theorem actualNativeTestConeRightRaw_zeroLeft21 (t : L.Test X Y Z)
    {p q n : ℤ} (e : p+q=n) (g : (L.hom U V).X q) :
    actualNativeTestConeRightRaw31 t e (0 : (nativeTestConeDual21 t V).X p) g = 0 := by
  apply Prod.ext
  · change L.m e 0 g = 0
    rw [map_zero, LinearMap.zero_apply]
  · change L.m (show p+1+q=n+1 by omega) 0 g = 0
    rw [map_zero, LinearMap.zero_apply]

theorem actualNativeTestConeRightRaw_subLeft21 (t : L.Test X Y Z)
    {p q n : ℤ} (e : p+q=n) (a b : (nativeTestConeDual21 t V).X p) (g : (L.hom U V).X q) :
    actualNativeTestConeRightRaw31 t e (a-b) g =
    actualNativeTestConeRightRaw31 t e a g - actualNativeTestConeRightRaw31 t e b g := by
  apply Prod.ext
  · change L.m e (a.1-b.1) g = L.m e a.1 g - L.m e b.1 g
    rw [map_sub, LinearMap.sub_apply]
  · let e' : p+1+q=n+1 := by omega
    change L.m e' (a.2-b.2) g = L.m e' a.2 g - L.m e' b.2 g
    rw [map_sub, LinearMap.sub_apply]

private theorem dualConeTwistFst21 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : ℤ) (z : A × B) : (twist p z).1 = twist p z.1 := by
  by_cases h : p%2=0 <;> simp [twist,h]

private theorem dualConeTwistSnd21 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : ℤ) (z : A × B) : (twist p z).2 = twist p z.2 := by
  by_cases h : p%2=0 <;> simp [twist,h]

theorem actualNativeTestConeRightRaw_d21 (t : L.Test X Y Z) {p q n : ℤ} (e : p+q=n)
    (x : (nativeTestConeDual21 t V).X p) (g : (L.hom U V).X q) :
    (nativeTestCone21 t U).d n (actualNativeTestConeRightRaw31 t e x g) =
      nativeTestConeRight21 t (show p+1+q=n+1 by omega) ((nativeTestCone21 t V).d p x) g +
      twist p (nativeTestConeRight21 t (show p+(q+1)=n+1 by omega) x ((L.hom U V).d q g)) := by
  apply Prod.ext
  · change _ = _ + (twist p
      (nativeTestConeRight21 t (show p+(q+1)=n+1 by omega) x ((L.hom U V).d q g))).1
    rw [dualConeTwistFst21]
    change (L.hom U Y).d n (L.m e x.1 g) +
        L.m (zero_add (n+1)) t.f.val (L.m (show p+1+q=n+1 by omega) x.2 g) =
      L.m (show p+1+q=n+1 by omega)
        ((L.hom V Y).d p x.1 + L.m (zero_add (p+1)) t.f.val x.2) g +
      twist p (L.m (show p+(q+1)=n+1 by omega) x.1 ((L.hom U V).d q g))
    rw [L.leibniz e x.1 g,
      ← L.reassoc (zero_add (p+1)) (show p+1+q=n+1 by omega)
        (show p+1+q=n+1 by omega) (zero_add (n+1)) t.f.val x.2 g,
      map_add, LinearMap.add_apply]
    abel
  · change _ = _ + (twist p
      (nativeTestConeRight21 t (show p+(q+1)=n+1 by omega) x ((L.hom U V).d q g))).2
    rw [dualConeTwistSnd21]
    change -(L.hom U X).d (n+1) (L.m (show p+1+q=n+1 by omega) x.2 g) =
      L.m (show p+1+1+q=n+1+1 by omega) (-(L.hom V X).d (p+1) x.2) g +
      twist p (L.m (show p+1+(q+1)=n+1+1 by omega) x.2 ((L.hom U V).d q g))
    rw [L.leibniz (show p+1+q=n+1 by omega) x.2 g, twist_succ, map_neg, LinearMap.neg_apply]
    abel

#print axioms nativeTestConeRight_d21
end HigherReconstruction.PointRecovery.Morita.Table
end
