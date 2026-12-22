import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.DiagonalBRTVConvention
import HigherReconstruction.HHPeriodTakahashi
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



/-- Identification with the original Cat.thickOf only after checking
which triangulation an independently supplied table carries. -/
theorem ConeConvention.hull_iff {B : DG k C} (h : B.ConeConvention) (K X : O) :
    B.world.enhancement.dg.Hull K X ↔ C.thickOf K X := by
  constructor
  · intro hg P t b
    induction hg with
    | base => exact b
    | @summand X Y n e _ ih =>
      obtain ⟨_,a,_,c,r⟩ := (B.gr_split X Y n).mp e
      exact t.split a c r ih
    | @cone X Y Z e _ _ ih jh =>
      obtain ⟨a,b,c,tr⟩ := (h.triples X Y Z).mpr e
      exact t.cone tr ih jh
  · intro hg
    have ht : C.Thick (B.world.enhancement.dg.Hull K) := by
      constructor
      · intro X Y n a b ha hb e y
        exact .summand ((B.gr_split X Y n).mpr ⟨a,ha,b,hb,e⟩) y
      · intro X Y Z a b c e x y
        exact .cone ((h.triples X Y Z).mp ⟨a,b,c,e⟩) x y
    exact hg _ ht .base

theorem ConeConvention.hull_eq {B : DG k C} (h : B.ConeConvention) (K : O) :
    B.world.enhancement.hull K = (B.full (C.thickOf K)).world.enhancement := by
  have e : B.world.enhancement.dg.Hull K = C.thickOf K := funext fun X =>
    propext (h.hull_iff K X)
  rw [Category.hull,e]
  rfl

#print axioms ConeConvention.hull_iff
#print axioms ConeConvention.hull_eq
end DG
end HigherReconstruction.Periodic.Cat
end
