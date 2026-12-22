import HigherReconstruction.DiagonalBRTVNativeTestDualSigned21
import HigherReconstruction.DiagonalBRTVNativeTestDualXCoords21

/-! Exact contravariant row at H^n(X,W), on the same Test:
for dC=x·s, use -(-1)^n C·i-x·p, with its true f error
a boundary with primitive -C·h-(-1)^n x·q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z W : S} (t : L.Test X Y Z)
private theorem nativeTestDual_X_balance21 {M : Type*} [AddCommGroup M]
    (x a b c : M) : -(a+b)-((x+c)-a)=(-b-c)-x := by abel

theorem nativeTestDual_X_raw21 (w₀ : NativeTestIdConeLift31 t) (y : NativeTestDualXCoords21 t w₀)
    (n : ℤ) (x : L.ZMap X W (n+1)) (C : (L.hom Z W).X (n+1))
    (hC : (L.hom Z W).d (n+1) C =
      L.m (show n+1+(0+1)=n+1+1 by omega) x.val w₀.x.val.2) :
    ∃ v : L.ZMap Y W (n+1), ∃ P : (L.hom X W).X n,
      (L.hom X W).d n P = L.m (add_zero (n+1)) v.val t.f.val-x.val := by
  let s : (L.hom Z X).X (0+1) := w₀.x.val.2
  let p : (L.hom Y X).X 0 := y.toNativeTestDualYCoords21.p
  let q : (L.hom X X).X (-1) := y.q
  let e₀ : n+1+(-1)=n := by omega
  let e₁ : n+1+(0+1)=n+1+1 := by omega
  have hp : (L.hom Y X).d 0 p = -(L.m (add_zero (0+1:ℤ)) s t.i.val) :=
    y.toNativeTestDualYCoords21.dp
  have hq : (L.hom X X).d (-1) q = L.id X + L.m (zero_add (0:ℤ)) p t.f.val -
    L.m (show (0+1:ℤ)+(-1)=0 by decide) s t.h := y.dq
  let v : (L.hom Y W).X (n+1) :=
    -twist (n+1) (L.m (add_zero (n+1)) C t.i.val) - L.m (add_zero (n+1)) x.val p
  have hsi := L.reassoc e₁ (add_zero (n+1+1)) (add_zero (0+1:ℤ)) e₁ x.val s t.i.val
  have hv : (L.hom Y W).d (n+1) v = 0 := by
    change (L.hom Y W).d (n+1)
      (-twist (n+1) (L.m (add_zero (n+1)) C t.i.val) -
        L.m (add_zero (n+1)) x.val p) = 0
    rw [map_sub,map_neg,twist_map,nativeTestDual_comp_dClosedRight21 (add_zero (n+1)) C t.i,
      hC,hsi,nativeTestDual_comp_dClosedLeft21 (add_zero (n+1)) x p,hp,map_neg,nativeTestDual_twist_neg21,
      sub_self]
  refine ⟨⟨v,hv⟩,-L.m e₀ C t.h - twist (n+1) (L.m e₀ x.val q),?_⟩
  change (L.hom X W).d n (-L.m e₀ C t.h - twist (n+1) (L.m e₀ x.val q)) =
    L.m (add_zero (n+1)) v t.f.val-x.val
  have hsh := L.reassoc e₁ (show n+1+1+(-1)=n+1 by omega)
    (show (0+1:ℤ)+(-1)=0 by decide) (add_zero (n+1)) x.val s t.h
  have hif := L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add (0:ℤ))
    (add_zero (n+1)) C t.i.val t.f.val
  have hpf := L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add (0:ℤ))
    (add_zero (n+1)) x.val p t.f.val
  have h₁ : (L.hom X W).d n (L.m e₀ C t.h) =
      L.m (add_zero (n+1)) x.val (L.m (show (0+1:ℤ)+(-1)=0 by decide) s t.h) +
      twist (n+1) (L.m (add_zero (n+1)) (L.m (add_zero (n+1)) C t.i.val) t.f.val) := by
    rw [L.leibniz e₀ C t.h,hC,t.dh,hsh,hif]
    rfl
  have h₂ : (L.hom X W).d n (twist (n+1) (L.m e₀ x.val q)) =
      L.m (add_zero (n+1)) x.val (L.id X + L.m (zero_add (0:ℤ)) p t.f.val -
        L.m (show (0+1:ℤ)+(-1)=0 by decide) s t.h) := by
    rw [twist_map,nativeTestDual_comp_dClosedLeft21,hq,nativeTestDual_twist_twice21]
    rfl
  rw [map_sub,map_neg,h₁,h₂]
  change _ = L.m (add_zero (n+1))
    (-twist (n+1) (L.m (add_zero (n+1)) C t.i.val) -
      L.m (add_zero (n+1)) x.val p) t.f.val-x.val
  have hsub (a b : (L.hom Y W).X (n+1)) :
      L.m (add_zero (n+1)) (a-b) t.f.val =
        L.m (add_zero (n+1)) a t.f.val-L.m (add_zero (n+1)) b t.f.val := by
    rw [map_sub,LinearMap.sub_apply]
  have hneg (a : (L.hom Y W).X (n+1)) :
      L.m (add_zero (n+1)) (-a) t.f.val = -L.m (add_zero (n+1)) a t.f.val := by
    rw [map_neg,LinearMap.neg_apply]
  rw [hsub,hneg,nativeTestDual_comp_twistLeft21,hpf,map_sub,map_add,(L.unit x.val).2]
  let A₀ : (L.hom X W).X (n+1) :=
    L.m (add_zero (n+1)) x.val (L.m (show (0+1:ℤ)+(-1)=0 by decide) s t.h)
  let B₀ : (L.hom X W).X (n+1) :=
    twist (n+1) (L.m (add_zero (n+1)) (L.m (add_zero (n+1)) C t.i.val) t.f.val)
  let C₀ : (L.hom X W).X (n+1) :=
    L.m (add_zero (n+1)) x.val (L.m (zero_add (0:ℤ)) p t.f.val)
  change -(A₀+B₀)-((x.val+C₀)-A₀)=(-B₀-C₀)-x.val
  exact nativeTestDual_X_balance21 x.val A₀ B₀ C₀

#print axioms nativeTestDual_X_raw21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
