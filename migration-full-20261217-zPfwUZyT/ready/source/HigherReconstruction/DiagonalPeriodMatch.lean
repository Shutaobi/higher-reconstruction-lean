import HigherReconstruction.DiagonalPeriodCohom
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

def zeroClass (X Y : O) : B.chain.table.Hom X Y 0 ≃ₗ[k] C.space k X Y 0 :=
  (LinearEquiv.ofBijective _ (B.chain.changeH_bij X Y 0)).trans (B.cohom X Y 0)

theorem unitClass (X : O) : (B.zeroClass X X (B.chain.table.ident X)).val = C.one X :=
  B.one X

theorem composeClass (g : B.chain.table.Hom Y Z 0) (r : B.chain.table.Hom X Y 0) :
    (B.zeroClass X Z (B.chain.table.comp (zero_add 0) g r)).val =
      C.mul (B.zeroClass X Y r).val (B.zeroClass Y Z g).val := by
  obtain ⟨g,rfl⟩ := (exacts _ _).mkQ_surjective g
  obtain ⟨r,rfl⟩ := (exacts _ _).mkQ_surjective r
  rw [Table.comp_cls]
  exact B.mul (B.chain.unpack X Y 0 r) (B.chain.unpack Y Z 0 g)

theorem isomorphism (e : C.Iso X Y 0) : Nonempty (B.chain.table.Match X Y) := by
  obtain ⟨x,hx⟩ := (B.zeroClass X Y).surjective ⟨e.hom,e.grade⟩
  obtain ⟨y,hy⟩ := (B.zeroClass Y X).surjective ⟨e.inv,by simpa only [neg_zero] using e.cog⟩
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  refine ⟨⟨x,y,?_,?_⟩⟩
  · apply (B.zeroClass X X).injective
    apply Subtype.ext
    rw [composeClass,unitClass]
    exact (congrArg₂ C.mul (congrArg Subtype.val hx) (congrArg Subtype.val hy)).trans e.left
  · apply (B.zeroClass Y Y).injective
    apply Subtype.ext
    rw [composeClass,unitClass]
    exact (congrArg₂ C.mul (congrArg Subtype.val hy) (congrArg Subtype.val hx)).trans e.right

#print axioms composeClass
#print axioms isomorphism
end DG
end HigherReconstruction.Periodic.Cat
end
