import HigherReconstruction.DiagonalPeriodFunctor
import HigherReconstruction.DiagonalPeriodMatch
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


namespace DG.Strict
variable {C : Cat.{u} O} [Enriched k C] {B : DG k C}
    {O' : Type v} {C' : Cat.{u} O'} [Enriched k C'] {B' : DG k C'}
    {f : O → O'} {F : Functor C C' f}

def translate (t : Strict B B' F) (q : t.Quasi) :
    QuasiEquivalence B.world.enhancement B'.world.enhancement where
  toEmbedding := t.actual.lift q.1
  dense Z := by
    obtain ⟨X,⟨e⟩⟩ := q.2 Z
    exact ⟨X,B'.isomorphism e⟩

#print axioms translate
end DG.Strict

/-- This changes coordinates on every Hom complex of the given path.
It does not use a Morita hypothesis to guess a replacement path. -/
def Path.route {X Y : World.{u,v} k} (p : Path X Y) :
    Route X.enhancement Y.enhancement := by
  induction p with
  | forward a q => exact .forward (a.translate q)
  | symm _ ih => exact ih.symm
  | comp _ _ ih jh => exact ih.trans jh

theorem DG.full_table {C : Cat.{u} O} [Enriched k C] (B : DG k C) (P : O → Prop) :
    (B.full P).world.enhancement.dg =
      B.world.enhancement.dg.full (fun x : Subtype P => x.val) := rfl

#print axioms Path.route
#print axioms DG.full_table
#check Path.route
end HigherReconstruction.Periodic.Cat
end
