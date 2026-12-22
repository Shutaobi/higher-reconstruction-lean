import HigherReconstruction.DiagonalBRTVNativeTestDualSigned21

/-! Exact contravariant row at H^n(Z,W), on the same Test:
if dB=z·i, use z·h-(-1)^n B·f. Only the chosen identity
lift is used, so this row does not need either dual cone primitive. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z W : S} (t : L.Test X Y Z)
variable (w₀ : NativeTestIdConeLift31 t)

theorem nativeTestDual_Z_raw21 (n : ℤ) (z : L.ZMap Z W (n+1)) (B : (L.hom Y W).X n)
    (hB : (L.hom Y W).d n B = L.m (add_zero (n+1)) z.val t.i.val) :
    ∃ v : L.ZMap X W n, ∃ P : (L.hom Z W).X n,
      (L.hom Z W).d n P =
        L.m (show n+(0+1)=n+1 by omega) v.val w₀.x.val.2-z.val := by
  let b : (L.hom Z Y).X 0 := w₀.x.val.1
  let s : (L.hom Z X).X (0+1) := w₀.x.val.2
  let u₀ : (L.hom Z Z).X (-1) := -w₀.b
  let e₀ : n+1+(-1)=n := by omega
  let e₁ : n+(0+1)=n+1 := by omega
  let v : (L.hom X W).X n := L.m e₀ z.val t.h - twist (n+1) (L.m (add_zero n) B t.f.val)
  have hfi := L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add (0:ℤ))
    (add_zero (n+1)) z.val t.i.val t.f.val
  have hv : (L.hom X W).d n v = 0 := by
    change (L.hom X W).d n
      (L.m e₀ z.val t.h - twist (n+1) (L.m (add_zero n) B t.f.val)) = 0
    rw [map_sub,nativeTestDual_comp_dClosedLeft21 e₀ z t.h,t.dh,
      twist_map,nativeTestDual_comp_dClosedRight21 (add_zero n) B t.f,hB]
    exact sub_eq_zero.mpr (congrArg (twist (n+1)) hfi.symm)
  refine ⟨⟨v,hv⟩,twist (n+1) (L.m e₀ z.val u₀)-L.m (add_zero n) B b,?_⟩
  change (L.hom Z W).d n (twist (n+1) (L.m e₀ z.val u₀)-L.m (add_zero n) B b) =
    L.m e₁ v s-z.val
  have hb : (L.hom Z Y).d 0 b = -(L.m (zero_add (0+1:ℤ)) t.f.val s) :=
    nativeTestDualId_fst_d21 t w₀
  have h₁ : (L.hom Z W).d n (twist (n+1) (L.m e₀ z.val u₀)) =
      L.m (add_zero (n+1)) z.val ((L.hom Z Z).d (-1) u₀) := by
    rw [twist_map,nativeTestDual_comp_dClosedLeft21,nativeTestDual_twist_twice21]
    rfl
  have h₂ : (L.hom Z W).d n (L.m (add_zero n) B b) =
      L.m (add_zero (n+1)) (L.m (add_zero (n+1)) z.val t.i.val) b +
        twist (n+1) (L.m e₁ (L.m (add_zero n) B t.f.val) s) := by
    rw [L.leibniz,hB,hb,map_neg,nativeTestDual_twist_neg21,twist_succ,
      L.reassoc (add_zero n) e₁ (zero_add (0+1:ℤ)) e₁ B t.f.val s]
  have hi := L.reassoc (add_zero (n+1)) (add_zero (n+1)) (zero_add (0:ℤ))
    (add_zero (n+1)) z.val t.i.val b
  have hh := L.reassoc e₀ e₁ (show (-1:ℤ)+(0+1)=0 by decide)
    (add_zero (n+1)) z.val t.h s
  have hid0 : L.m (zero_add (0:ℤ)) t.i.val b +
      L.m (show (-1:ℤ)+(0+1)=0 by decide) t.h s =
      L.id Z + (show (L.hom Z Z).X 0 from (L.hom Z Z).d (-1) u₀) :=
    nativeTestDualId_coords21 t w₀
  have hh' := congrArg (fun a : (L.hom Z Z).X 0 => L.m (add_zero (n+1)) z.val a) hid0
  simp only [map_add,(L.unit z.val).2] at hh'
  rw [← hi,← hh] at hh'
  rw [map_sub,h₁,h₂]
  change _ = L.m e₁ (L.m e₀ z.val t.h - twist (n+1) (L.m (add_zero n) B t.f.val)) s-z.val
  rw [map_sub,LinearMap.sub_apply,nativeTestDual_comp_twistLeft21]
  calc
    _ = (z.val + L.m (add_zero (n+1)) z.val ((L.hom Z Z).d (-1) u₀)) -
        z.val - (L.m (add_zero (n+1)) (L.m (add_zero (n+1)) z.val t.i.val) b +
          twist (n+1) (L.m e₁ (L.m (add_zero n) B t.f.val) s)) := by abel
    _ = _ := by rw [← hh']; abel

#print axioms nativeTestDual_Z_raw21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
