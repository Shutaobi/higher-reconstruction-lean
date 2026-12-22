import HigherReconstruction.DiagonalBRTVNativeTestConeRightRaw31

/-! Precomposition by an actual closed degree-zero arrow is a chain
map on the two cone terms. The representing checks form the literal
commuting square, not a derived identification on different labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U V : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestConePreChain31 (j : L.ZMap U V 0) :
    Chain (mappingCone (Table.post V c.f)) (mappingCone (Table.post U c.f)) where
  app n := (((Table.pre Y j).app n).comp (LinearMap.fst _ _ _)).prod
    (((Table.pre X j).app (n+1)).comp (LinearMap.snd _ _ _))
  comm n x := by
    apply Prod.ext
    · change (L.hom U Y).d n ((Table.pre Y j).app n x.1) +
          L.m (zero_add (n+1)) c.f.val ((Table.pre X j).app (n+1) x.2) =
        (Table.pre Y j).app (n+1) ((L.hom V Y).d n x.1 + L.m (zero_add (n+1)) c.f.val x.2)
      rw [(Table.pre Y j).comm,map_add]
      have h := L.reassoc (zero_add (n+1)) (add_zero (n+1)) (add_zero (n+1))
        (zero_add (n+1)) c.f.val x.2 j.val
      exact congrArg (fun a : (L.hom U Y).X (n+1) =>
        (Table.pre Y j).app (n+1) ((L.hom V Y).d n x.1) + a) h.symm
    · change -(L.hom U X).d (n+1) ((Table.pre X j).app (n+1) x.2) =
        (Table.pre X j).app (n+1+1) (-(L.hom V X).d (n+1) x.2)
      rw [(Table.pre X j).comm,map_neg]

theorem actualNativeTestConePre_read31 (j : L.ZMap U V 0)
    (n : ℤ) (x : (mappingCone (Table.post V c.f)).X n) :
    (actualNativeTestConePreChain31 c j).app n x =
      actualNativeTestConeRightRaw31 c (add_zero n) x j.val := rfl

theorem actualNativeTestConePre_checkComm31 (j : L.ZMap U V 0)
    (n : ℤ) (x : (mappingCone (Table.post V c.f)).X n) :
    (c.check U).app n ((actualNativeTestConePreChain31 c j).app n x) =
      (Table.pre Z j).app n ((c.check V).app n x) := by
  rw [actualNativeTestConePre_read31]
  exact actualNativeTestConeRightRaw_eval31 c (add_zero n) x j.val

#print axioms actualNativeTestConePreChain31
#print axioms actualNativeTestConePre_read31
#print axioms actualNativeTestConePre_checkComm31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
