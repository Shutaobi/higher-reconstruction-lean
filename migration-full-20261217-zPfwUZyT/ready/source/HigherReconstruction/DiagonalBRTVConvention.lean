import HigherReconstruction.DiagonalBRTVPeriod
import HigherReconstruction.DiagonalBRTVCarries
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
open HigherReconstruction.PointRecovery.Morita
open DiagonalTower DiagonalWeights DiagonalEnriched
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
    {X Y Z : O} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000


namespace DG
variable {C : Cat.{u} O} [Enriched k C] (B : DG k C)


/-- The ordinary triangulation is the one obtained from this dg
enhancement. Only the third-object part is needed, with the first
arrow fixed: representability by Z of the ordinary Yoneda mapping cone
of f if and only if the image of [f] admits a distinguished triangle
with third vertex Z. This involves no other category, ring, point,
comparison functor, chosen equivalence, or support condition.
The explicit witness has differential dh = i f and acts on every
representable by (b,a) ↦ i b + h a. -/
def ConeConvention : Prop :=
  ∀ X Y Z : O, ∀ f : B.chain.table.ZMap X Y 0,
    (∃ (b : C.Hom Y Z) (c : C.Hom Z X),
      C.Triangle (B.gradeClass X Y 0 (Table.degreeZero f)).val b c) ↔
    ∃ w : B.chain.table.Test X Y Z, w.f = f ∧ w.represents

theorem ConeConvention.triples {B : DG k C} (h : B.ConeConvention) (X Y Z : O) :
    (∃ (a : C.Hom X Y) (b : C.Hom Y Z) (c : C.Hom Z X), C.Triangle a b c) ↔
      B.world.enhancement.dg.IsCone X Y Z := by
  constructor
  · rintro ⟨a,b,c,t⟩
    obtain ⟨g,hg⟩ := (B.gradeClass X Y 0).surjective ⟨a,t.ga⟩
    obtain ⟨f,rfl⟩ := (exacts _ _).mkQ_surjective g
    obtain ⟨s,_,hs⟩ := (h X Y Z f).mp ⟨b,c,by rw [Table.degreeZero,hg];exact t⟩
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨_,(h X Y Z s.f).mpr ⟨s,rfl,hs⟩⟩

#print axioms ConeConvention.triples

end DG
end HigherReconstruction.Periodic.Cat
end
