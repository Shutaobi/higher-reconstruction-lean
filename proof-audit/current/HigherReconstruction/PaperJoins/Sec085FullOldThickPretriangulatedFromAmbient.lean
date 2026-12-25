import HigherReconstruction.PaperJoins.Sec085GenuineOldReadImpliesConeConvention
import HigherReconstruction.DiagonalBRTVAdmitShift

/-! A full thick DG subcategory contains the actual shifted objects and
the actual represented cones of its arrows. We only restrict Hom labels;
we neither prescribe cones on the new subcategory nor require its
embedding into the ambient to be essentially surjective. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
universe u v
set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 850000
variable {k : Type u} [Field k] {O : Type v}
  {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
  (A : DG k C) (P : O → Prop)

theorem actualFullOldThickPretriangulatedFromAmbient85
    (thick : C.Thick P) (con : A.ConeConvention) (pre : A.chain.table.Pretriangulated) :
    (A.full P).chain.table.Pretriangulated := by
  constructor
  · intro X n
    obtain ⟨Z,a,b,l,r⟩ := pre.1 X.val n
    have cut : A.world.enhancement.dg.GrSplit Z X.val n := ⟨a,b,l⟩
    obtain ⟨i,hi,p,hp,hip⟩ := (A.gr_split Z X.val n).mp cut
    exact ⟨(⟨Z,thick.split hi hp hip X.property⟩ : Subtype P),a,b,l,r⟩
  · intro X Y v
    let f : A.chain.table.ZMap X.val Y.val 0 := v
    obtain ⟨Z,t,eqt,ht⟩ := pre.2 X.val Y.val f
    obtain ⟨b,c,T⟩ := (con X.val Y.val Z f).mpr ⟨t,eqt,ht⟩
    let Z₀ : Subtype P := ⟨Z,thick.cone T X.property Y.property⟩
    let t₀ : (A.full P).chain.table.Test X Y Z₀ := ⟨t.f,t.i,t.h,t.dh⟩
    exact ⟨Z₀,t₀,eqt,fun W => ht W.val⟩

theorem actualFullGenuinelyReadThickPretriangulated85
    (thick : C.Thick P) (read : GenuineOldPeriodicDGRead85 A) (pre : A.chain.table.Pretriangulated) :
    (A.full P).chain.table.Pretriangulated :=
  actualFullOldThickPretriangulatedFromAmbient85 A P thick
    (actualGenuineOldReadImpliesConeConvention85 A read) pre

#print axioms actualFullOldThickPretriangulatedFromAmbient85
#print axioms actualFullGenuinelyReadThickPretriangulated85
end HigherReconstruction.Periodic.Cat.DG
end
