import HigherReconstruction.PeifferCountStep
/-!
# Original-field descent inputs from two generic, field-only theorems
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open scoped Classical
universe u w
variable {k : Type u} [Field k] 
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 200000

open DiagonalTower DiagonalWeights PointRecovery.Morita DiagonalClasses

open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
variable {I B : Type w} [Fintype I] [Fintype B] {b : I → P k I} {e : Bool}
    {J : ℤ → Type} [∀ n, Fintype (J n)] {μ : Ops k (Sigma J)}

theorem iff_target [DecidableEq I] (hm : Minimal (susp J) μ) :
    HasMap e b μ hm ↔
      Nonempty (ToTarget (susp J) μ (graded k I e) (operations b e)) := by
  constructor
  · intro h
    obtain ⟨a⟩ := arrow hm h
    exact ⟨asTarget a⟩
  · rintro ⟨a⟩
    exact Reverse.has ⟨a.f,a.empty,a.grade,a.chain,a.qi⟩ hm

theorem Kadeishvili.existence (p : Kadeishvili.{u,max u w} k) : Existence k I := by
  intro b e J _ c
  obtain ⟨m,hm,v⟩ := p (present b e) J c
  exact ⟨m,hm,(iff_target hm).mpr v⟩

theorem Crossing.transport (p : Crossing.{u,max u w} k) : Along k I B := by
  intro b c e z J _ m hm a
  apply (iff_target hm).mpr
  exact (p.path z (plain hm) (present b e) (present c e)).mp ((iff_target hm).mp a)

theorem common_of_zigzag (p : Kadeishvili.{u,max u w} k) (q : Crossing.{u,max u w} k)
    {c : B → P k B} (db : HExt.Deep b) (z : Zigzag (HExt.model b e) (HExt.model c e)) :
    Common (Coord I e) e b c :=
  original p.existence q.transport db z

#print axioms iff_target
#print axioms Kadeishvili.existence
#print axioms Crossing.transport
#print axioms common_of_zigzag

end HigherReconstruction.ContactDescent.Small.Bridge

