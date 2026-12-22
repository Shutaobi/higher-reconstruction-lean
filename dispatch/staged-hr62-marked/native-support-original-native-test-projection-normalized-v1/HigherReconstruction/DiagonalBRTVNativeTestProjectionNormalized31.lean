import HigherReconstruction.DiagonalBRTVNativeTestProjectionMatchesComp31
import HigherReconstruction.DiagonalBRTVNativeCohomGradeTransport31

/-! Normalize the real all-degree Test comparison to degree q, not
the syntactic degree 0+q. Only the exact equality of those degrees is
transported. The connecting class is still chosen from this same Test. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower
open DiagonalClasses (H cls exacts onH)
universe u v w
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k}
  {S : Type w} {L : Table.{u,v,w} k S} {X Y Z W : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeConeProjection_castGrade31 (f : Chain D E) {i j : ℤ}
    (e : i=j) (a : H (mappingCone f) i) :
    cast (congrArg (fun n => H D (n+1)) e) (actualNativeConeProjectionH31 f i a) =
      actualNativeConeProjectionH31 f j (cast (congrArg (H (mappingCone f)) e) a) := by
  subst j
  rfl

theorem actualNativeTestLeftIdCycle_castClass31 {q : ℤ} (z : L.ZMap W Z q) :
    cast (congrArg (L.Hom W Z) (zero_add q))
        (cls (L.hom W Z) (0+q) (actualNativeTestLeftIdCycle31 z)) =
      cls (L.hom W Z) q z := by
  have hz : cls (L.hom W Z) (0+q) (actualNativeTestLeftIdCycle31 z) =
      L.comp (show 0+q=0+q from rfl) (L.ident Z) (cls (L.hom W Z) q z) :=
    (L.comp_cls rfl ⟨L.id Z,L.closed Z⟩ z).symm
  exact (congrArg (cast (congrArg (L.Hom W Z) (zero_add q))) hz).trans
    ((actualNativeComp_castCod31 (zero_add q) rfl (L.ident Z) (cls (L.hom W Z) q z)).trans
      (L.unitH (cls (L.hom W Z) q z)).1)

theorem actualNativeTestProjection_matchesCompNormalized31 (hc : c.represents) (q : ℤ)
    (a : H (mappingCone (Table.post W c.f)) q) :
    actualNativeConeProjectionH31 (Table.post W c.f) q a =
      L.comp (show (0+1)+q=q+1 by omega) (actualNativeTestConnectingClass31 c hc)
        (onH (c.check W) q a) := by
  let C₀ := mappingCone (Table.post W c.f)
  let e : 0+q=q := zero_add q
  let b : H C₀ (0+q) := cast (congrArg (H C₀) e.symm) a
  have hab : cast (congrArg (H C₀) e) b = a := actualNativeGradeCast_back31 e a
  obtain ⟨z,hz⟩ := (exacts (L.hom W Z) q).mkQ_surjective (onH (c.check W) q a)
  have hl : cast (congrArg (L.Hom W Z) e) (onH (c.check W) (0+q) b) =
      onH (c.check W) q a :=
    (actualNativeOnH_castGrade31 (c.check W) e b).trans (congrArg (onH (c.check W) q) hab)
  have hb : onH (c.check W) (0+q) b = cls (L.hom W Z) (0+q) (actualNativeTestLeftIdCycle31 z) :=
    (actualNativeGradeCast_injective31 (F:=L.Hom W Z) e)
      (hl.trans (hz.symm.trans (actualNativeTestLeftIdCycle_castClass31 z).symm))
  have hp := actualNativeTestProjection_matchesComp31 c hc z b hb
  have hm := actualNativeConeProjection_castGrade31 (Table.post W c.f) e b
  have h₂ := actualNativeComp_castCod31 (congrArg (fun n : ℤ => n+1) e)
    (show (0+1)+q=(0+q)+1 by omega) (actualNativeTestConnectingClass31 c hc)
    (cls (L.hom W Z) q z)
  calc
    _ = cast (congrArg (fun n => L.Hom W X (n+1)) e)
        (actualNativeConeProjectionH31 (Table.post W c.f) (0+q) b) :=
      (hm.trans (congrArg (actualNativeConeProjectionH31 (Table.post W c.f) q) hab)).symm
    _ = _ := (congrArg (cast (congrArg (fun n => L.Hom W X (n+1)) e)) hp).trans
      (h₂.trans (congrArg (L.comp (show (0+1)+q=q+1 by omega)
        (actualNativeTestConnectingClass31 c hc)) hz))

#print axioms actualNativeConeProjection_castGrade31
#print axioms actualNativeTestLeftIdCycle_castClass31
#print axioms actualNativeTestProjection_matchesCompNormalized31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
