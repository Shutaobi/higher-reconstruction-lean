import HigherReconstruction.DiagonalBRTVNativeTestDualIdCoords21

/-! Elementary signed and quotient reads for the literal
contravariant exact sequence. All products are the original L.m. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
open DiagonalClasses (cls exacts cls_eq)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {A B C : S}

theorem nativeTestDual_twist_twice21 {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    twist n (twist n x) = x := by
  by_cases h : n%2=0 <;> simp [twist,h]

theorem nativeTestDual_twist_neg21 {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    twist n (-x) = -twist n x := by
  by_cases h : n%2=0 <;> simp [twist,h]

theorem nativeTestDual_comp_twistLeft21 {p q n : ℤ} (e : p+q=n)
    (l : ℤ) (x : (L.hom B C).X p) (y : (L.hom A B).X q) :
    L.m e (twist l x) y = twist l (L.m e x y) := by
  by_cases h : l%2=0 <;> simp [twist,h]

theorem nativeTestDual_comp_dClosedLeft21 {p q n : ℤ}
    (e : p+q=n) (x : L.ZMap B C p) (y : (L.hom A B).X q) :
    (L.hom A C).d n (L.m e x.val y) =
      twist p (L.m (show p+(q+1)=n+1 by omega) x.val ((L.hom A B).d q y)) := by
  rw [L.leibniz e x.val y,show (L.hom B C).d p x.val = 0 from x.property,
    map_zero,LinearMap.zero_apply,zero_add]

theorem nativeTestDual_class_zero_iff21 (n : ℤ) (z : L.ZMap A B (n+1)) :
    cls (L.hom A B) (n+1) z = 0 ↔
      ∃ b : (L.hom A B).X n, (L.hom A B).d n b = z.val := by
  exact (Submodule.Quotient.mk_eq_zero (exacts (L.hom A B) (n+1))).trans
    (DiagonalEnriched.boundary_at (D:=L.hom A B) (n:=n) z.val)

theorem nativeTestDual_class_eq_iff21 (n : ℤ) (z y : L.ZMap A B (n+1)) :
    cls (L.hom A B) (n+1) z = cls (L.hom A B) (n+1) y ↔
      ∃ b : (L.hom A B).X n, (L.hom A B).d n b = z.val-y.val :=
  (cls_eq z y).trans (DiagonalEnriched.boundary_at (D:=L.hom A B) (n:=n) (z.val-y.val))

#print axioms nativeTestDual_comp_dClosedLeft21
#print axioms nativeTestDual_comp_twistLeft21
#print axioms nativeTestDual_class_zero_iff21
#print axioms nativeTestDual_class_eq_iff21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
