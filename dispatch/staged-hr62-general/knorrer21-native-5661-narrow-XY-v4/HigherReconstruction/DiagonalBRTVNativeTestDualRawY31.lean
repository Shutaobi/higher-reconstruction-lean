import HigherReconstruction.DiagonalBRTVNativeTestDualSigned21
import HigherReconstruction.DiagonalBRTVNativeTestDualYCoords21

/-! Exact contravariant row at H^n(Y,W), on actual representatives.
Given dA=vf, the extension is v·b+(-1)^n A·s using the chosen id
lift (b,s); the restriction error is the displayed native boundary. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z W : S} (t : L.Test X Y Z)
theorem nativeTestDual_Y_raw21 (w₀ : NativeTestIdConeLift31 t) (y : NativeTestDualYCoords21 t w₀)
    (n : ℤ) (v : L.ZMap Y W (n+1)) (A : (L.hom X W).X n)
    (hA : (L.hom X W).d n A = L.m (add_zero (n+1)) v.val t.f.val) :
    ∃ z : L.ZMap Z W (n+1), ∃ P : (L.hom Y W).X n,
      (L.hom Y W).d n P = L.m (add_zero (n+1)) z.val t.i.val-v.val := by
  let b : (L.hom Z Y).X 0 := w₀.x.val.1
  let s : (L.hom Z X).X (0+1) := w₀.x.val.2
  have hb : (L.hom Z Y).d 0 b = -(L.m (zero_add (0+1:ℤ)) t.f.val s) :=
    nativeTestDualId_fst_d21 t w₀
  have hs : (L.hom Z X).d (0+1) s = 0 := (nativeTestDualConnectionCycle21 t w₀).property
  have hy : (L.hom Y Y).d (-1) y.a =
    L.m (zero_add (0:ℤ)) b t.i.val - L.id Y - L.m (zero_add (0:ℤ)) t.f.val y.p := y.da
  have hp : (L.hom Y X).d 0 y.p = -(L.m (add_zero (0+1:ℤ)) s t.i.val) := y.dp
  let e : n+(0+1)=n+1 := by omega
  let e' : n+1+(0+1)=n+1+1 := by omega
  let z : (L.hom Z W).X (n+1) := L.m (add_zero (n+1)) v.val b + twist (n+1) (L.m e A s)
  have hd₁ : (L.hom Z W).d (n+1) (L.m (add_zero (n+1)) v.val b) =
      -twist (n+1) (L.m e' (L.m (add_zero (n+1)) v.val t.f.val) s) := by
    rw [nativeTestDual_comp_dClosedLeft21, hb, map_neg, nativeTestDual_twist_neg21,
      ← L.reassoc (add_zero (n+1)) e' (zero_add (0+1:ℤ)) e' v.val t.f.val s]
  have hd₂ : (L.hom Z W).d (n+1) (L.m e A s) =
      L.m e' (L.m (add_zero (n+1)) v.val t.f.val) s := by
    rw [L.leibniz e A s,hs,map_zero,hA]
    simp [twist]
  have hz : (L.hom Z W).d (n+1) z = 0 := by
    change (L.hom Z W).d (n+1) (L.m (add_zero (n+1)) v.val b + twist (n+1) (L.m e A s)) = 0
    rw [map_add,twist_map,hd₁,hd₂,neg_add_cancel]
  let e₀ : n+1+(-1)=n := by omega
  refine ⟨⟨z,hz⟩,twist (n+1) (L.m e₀ v.val y.a)+L.m (add_zero n) A y.p,?_⟩
  change (L.hom Y W).d n (twist (n+1) (L.m e₀ v.val y.a) + L.m (add_zero n) A y.p) =
    L.m (add_zero (n+1)) z t.i.val-v.val
  have h₁ : (L.hom Y W).d n (twist (n+1) (L.m e₀ v.val y.a)) =
      L.m (add_zero (n+1)) v.val (L.m (zero_add (0:ℤ)) b t.i.val - L.id Y -
        L.m (zero_add (0:ℤ)) t.f.val y.p) := by
    rw [twist_map,nativeTestDual_comp_dClosedLeft21,hy,nativeTestDual_twist_twice21]
    rfl
  have h₂ : (L.hom Y W).d n (L.m (add_zero n) A y.p) =
      L.m (add_zero (n+1)) (L.m (add_zero (n+1)) v.val t.f.val) y.p +
        twist (n+1) (L.m e A (L.m (add_zero (0+1:ℤ)) s t.i.val)) := by
    rw [L.leibniz (add_zero n) A y.p,hA,hp,map_neg,nativeTestDual_twist_neg21,twist_succ]
  have hin : L.m (add_zero (n+1)) (L.m (add_zero (n+1)) v.val b) t.i.val =
      L.m (add_zero (n+1)) v.val (L.m (zero_add (0:ℤ)) b t.i.val) :=
    L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add (0:ℤ)) (add_zero (n+1)) v.val b t.i.val
  have hfp : L.m (add_zero (n+1)) (L.m (add_zero (n+1)) v.val t.f.val) y.p =
      L.m (add_zero (n+1)) v.val (L.m (zero_add (0:ℤ)) t.f.val y.p) :=
    L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add (0:ℤ)) (add_zero (n+1)) v.val t.f.val y.p
  have hsi : L.m (add_zero (n+1)) (L.m e A s) t.i.val =
      L.m e A (L.m (add_zero (0+1:ℤ)) s t.i.val) :=
    L.reassoc e (add_zero (n+1)) (add_zero (0+1:ℤ)) e A s t.i.val
  rw [map_add,h₁,h₂,hfp]
  change _ = L.m (add_zero (n+1)) (L.m (add_zero (n+1)) v.val b + twist (n+1) (L.m e A s)) t.i.val-v.val
  rw [map_add, LinearMap.add_apply,nativeTestDual_comp_twistLeft21,hin,hsi,
    map_sub,map_sub,(L.unit v.val).2]
  abel

#print axioms nativeTestDual_Y_raw21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
