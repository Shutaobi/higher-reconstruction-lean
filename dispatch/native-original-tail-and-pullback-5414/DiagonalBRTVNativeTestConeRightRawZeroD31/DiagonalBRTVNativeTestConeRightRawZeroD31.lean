import HigherReconstruction.DiagonalBRTVNativeTestConeRightRaw31

/-! An actual closed degree-zero cone cochain acts as a chain map
under right composition, even on the original nonclosed cochains. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalWeights
open DiagonalClasses (cycles)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U V : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestConeRightRaw_zeroD31 (q : ℤ)
    (x : cycles (mappingCone (Table.post V c.f)) 0) (z : (L.hom U V).X q) :
    (mappingCone (Table.post U c.f)).d q (actualNativeTestConeRightRaw31 c (zero_add q) x.val z) =
      actualNativeTestConeRightRaw31 c (zero_add (q+1)) x.val ((L.hom U V).d q z) := by
  let t : (0+1 : ℤ)+q=q+1 := by omega
  let t' : (0+1 : ℤ)+(q+1)=q+1+1 := by omega
  have h₁ : (L.hom V Y).d 0 x.val.1 + L.m (zero_add (0+1)) c.f.val x.val.2 = 0 :=
    congrArg Prod.fst x.property
  have h₂ := congrArg Prod.snd x.property
  change -(L.hom V X).d (0+1) x.val.2 = 0 at h₂
  have h₂' : (L.hom V X).d (0+1) x.val.2 = 0 := neg_eq_zero.mp h₂
  apply Prod.ext
  · change (L.hom U Y).d q (L.m (zero_add q) x.val.1 z) +
      L.m (zero_add (q+1)) c.f.val (L.m t x.val.2 z) =
        L.m (zero_add (q+1)) x.val.1 ((L.hom U V).d q z)
    rw [L.leibniz, ← L.reassoc (zero_add (0+1)) t t (zero_add (q+1)) c.f.val x.val.2 z]
    let F : (L.hom V Y).X (0+1) →ₗ[k] (L.hom U Y).X (q+1) := (L.m t).flip z
    have ha : L.m t ((L.hom V Y).d 0 x.val.1) z +
        L.m t (L.m (zero_add (0+1)) c.f.val x.val.2) z = 0 := by
      have h := congrArg F h₁
      rw [map_add,map_zero] at h
      exact h
    rw [show twist (0:ℤ) (L.m (zero_add (q+1)) x.val.1 ((L.hom U V).d q z)) =
      L.m (zero_add (q+1)) x.val.1 ((L.hom U V).d q z) by simp [twist]]
    calc
      _ = ((L.m t ((L.hom V Y).d 0 x.val.1) z) +
          (L.m t (L.m (zero_add (0+1)) c.f.val x.val.2) z)) +
          L.m (zero_add (q+1)) x.val.1 ((L.hom U V).d q z) := by abel
      _ = _ := by rw [ha,zero_add]
  · change -(L.hom U X).d (q+1) (L.m t x.val.2 z) =
      L.m t' x.val.2 ((L.hom U V).d q z)
    rw [L.leibniz,h₂',map_zero,LinearMap.zero_apply,zero_add]
    simp [twist]

#print axioms actualNativeTestConeRightRaw_zeroD31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
