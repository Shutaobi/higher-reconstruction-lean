import HigherReconstruction.DiagonalBRTVGraded
import HigherReconstruction.DiagonalPeriodRoute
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

def gradeClass (X Y : O) (i : ℤ) : B.chain.table.Hom X Y i ≃ₗ[k] C.space k X Y i :=
  (LinearEquiv.ofBijective _ (B.chain.changeH_bij X Y i)).trans (B.cohom X Y i)

theorem grade_comp (e : j+i=n) (g : B.chain.table.Hom Y Z j) (r : B.chain.table.Hom X Y i) :
    (B.gradeClass X Z n (B.chain.table.comp e g r)).val =
      C.mul (B.gradeClass X Y i r).val (B.gradeClass Y Z j g).val := by
  obtain ⟨rfl⟩ : i+j=n := by omega
  obtain ⟨g,rfl⟩ := (exacts _ _).mkQ_surjective g
  obtain ⟨r,rfl⟩ := (exacts _ _).mkQ_surjective r
  rw [Table.comp_cls]
  exact B.mul (B.chain.unpack X Y i r) (B.chain.unpack Y Z j g)

theorem gr_split (X Y : O) (n : ℤ) :
    B.world.enhancement.dg.GrSplit X Y n ↔
      ∃ a ∈ C.W X Y n, ∃ b ∈ C.W Y X (-n), C.mul a b = C.one X := by
  change B.chain.table.GrSplit X Y n ↔ _
  have idX : (B.gradeClass X X 0 (B.chain.table.ident X)).val = C.one X := B.unitClass X
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨_, (B.gradeClass X Y n a).property,_,(B.gradeClass Y X (-n) b).property,?_⟩
    rw [← B.grade_comp (neg_add_cancel n),h,idX]
  · rintro ⟨a,ha,b,hb,h⟩
    obtain ⟨x,hx⟩ := (B.gradeClass X Y n).surjective ⟨a,ha⟩
    obtain ⟨y,hy⟩ := (B.gradeClass Y X (-n)).surjective ⟨b,hb⟩
    refine ⟨x,y,(B.gradeClass X X 0).injective (Subtype.ext ?_)⟩
    rw [B.grade_comp,idX,hx,hy]
    exact h

#print axioms grade_comp
#print axioms gr_split
end DG
end HigherReconstruction.Periodic.Cat
end
