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


namespace Chains.Map
variable {A : Chains k O} {L : Chains k U} {f : O → U} (t : Chains.Map A L f)

def restricted (X Y : O) : Chain (A.levels X Y) (L.levels (f X) (f Y)) where
  app n := (t.hom X Y).restrict (by
    intro a ha
    exact t.raw.grade (show a ∈ A.raw.W X Y n from ha))
  comm n x := Subtype.ext (t.chain x.val).symm

theorem change_natural (X Y : O) (n : ℤ) (x : A.table.Hom X Y n) :
    L.changeH (f X) (f Y) n (DiagonalClasses.onH (t.restricted X Y) n x) =
      t.onH X Y n (A.changeH X Y n x) := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  rfl

theorem restricted_quasi (X Y : O) (q : ∀ i, Function.Bijective (t.onH X Y i)) :
    Quasi (t.restricted X Y) := by
  apply Table.quasi_of_bij
  intro i
  have e := (q i).comp (A.changeH_bij X Y i)
  constructor
  · intro a b h
    apply e.injective
    exact (t.change_natural X Y i a).symm.trans
      ((congrArg _ h).trans (t.change_natural X Y i b))
  · intro y
    obtain ⟨x,hx⟩ := e.surjective (L.changeH (f X) (f Y) i y)
    exact ⟨x,(L.changeH_bij _ _ _).injective ((t.change_natural _ _ _ x).trans hx)⟩

def lift (q : ∀ X Y i, Function.Bijective (t.onH X Y i)) : A.table.Embedding L.table where
  obj := f
  arrow := {
    f := t.restricted
    one X := Subtype.ext (t.raw.one X)
    mul _ x y := Subtype.ext (t.raw.mul y.val x.val)
    quasi X Y := t.restricted_quasi X Y (q X Y) }

#print axioms restricted_quasi
#print axioms lift
end Chains.Map
end HigherReconstruction.Periodic.Cat
end
