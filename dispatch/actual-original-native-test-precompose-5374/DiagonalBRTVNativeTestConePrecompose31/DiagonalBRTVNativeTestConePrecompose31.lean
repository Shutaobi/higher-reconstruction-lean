import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalEnhancementHom

/-! For an actual native cone test, precomposition by a closed
homogeneous arrow acts on both actual cone coordinates and commutes
strictly with the original evaluation. This is the representative
naturality needed for the connecting class, not an arbitrary
cohomological triangle assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalWeights
open DiagonalClasses (cycles)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z W V : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem nativeTest_comp_d_closedRight31 {A B C : S} {p q n : ℤ}
    (e : p+q=n) (e' : p+1+q=n+1) (x : (L.hom B C).X p) (z : L.ZMap A B q) :
    (L.hom A C).d n (L.m e x z.val) = L.m e' ((L.hom B C).d p x) z.val := by
  rw [L.leibniz,show (L.hom A B).d q z.val = 0 from z.property,map_zero,twist_zero,add_zero]

def actualNativeTestConePrecomposeCycle31 {p q : ℤ}
    (x : cycles (mappingCone (Table.post W c.f)) p) (z : L.ZMap V W q) :
    cycles (mappingCone (Table.post V c.f)) (p+q) := by
  have e : p+1+q=p+q+1 := by omega
  have e' : p+1+1+q=p+q+1+1 := by omega
  have hx : (L.hom W Y).d p x.val.1 + L.m (zero_add (p+1)) c.f.val x.val.2 = 0 :=
    congrArg Prod.fst x.property
  have hy : (L.hom W X).d (p+1) x.val.2 = 0 := by
    have hh := congrArg Prod.snd x.property
    change -(L.hom W X).d (p+1) x.val.2 = 0 at hh
    exact neg_eq_zero.mp hh
  refine ⟨⟨L.m rfl x.val.1 z.val,L.m e x.val.2 z.val⟩,?_⟩
  apply Prod.ext
  · change
      (L.hom V Y).d (p+q) (L.m rfl x.val.1 z.val) +
        L.m (zero_add (p+q+1)) c.f.val (L.m e x.val.2 z.val) = 0
    rw [nativeTest_comp_d_closedRight31 rfl e x.val.1 z]
    have ha := L.reassoc (zero_add (p+1)) e e (zero_add (p+q+1)) c.f.val x.val.2 z.val
    rw [← ha]
    have hz := congrArg (fun a : (L.hom W Y).X (p+1) => L.m e a z.val) hx
    simpa only [map_add,LinearMap.add_apply,map_zero,LinearMap.zero_apply] using hz
  · change -(L.hom V X).d (p+q+1) (L.m e x.val.2 z.val) = 0
    rw [nativeTest_comp_d_closedRight31 e e' x.val.2 z,hy,map_zero,LinearMap.zero_apply,neg_zero]

theorem actualNativeTestConePrecompose_ev31 {p q : ℤ}
    (x : cycles (mappingCone (Table.post W c.f)) p) (z : L.ZMap V W q) :
    (c.check V).app (p+q) (actualNativeTestConePrecomposeCycle31 c x z).val =
      L.m rfl ((c.check W).app p x.val) z.val := by
  have e : p+1+q=p+q+1 := by omega
  have e₁ : -1+(p+1)=p := by omega
  have e₂ : -1+(p+q+1)=p+q := by omega
  change L.m (zero_add (p+q)) c.i.val (L.m rfl x.val.1 z.val) +
      L.m e₂ c.h (L.m e x.val.2 z.val) =
    L.m rfl (L.m (zero_add p) c.i.val x.val.1 + L.m e₁ c.h x.val.2) z.val
  rw [← L.reassoc (zero_add p) rfl rfl (zero_add (p+q)) c.i.val x.val.1 z.val,
    ← L.reassoc e₁ rfl e e₂ c.h x.val.2 z.val,map_add,LinearMap.add_apply]

#print axioms actualNativeTestConePrecomposeCycle31
#print axioms actualNativeTestConePrecompose_ev31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
