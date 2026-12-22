import HigherReconstruction.JYDisk
import HigherReconstruction.JXCite

/-!
Use the actual marked time and the built residue-line hull in the D₅ comparison.
Nothing here changes the mark or chooses a new marking of the periodic model.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open HHPrimitive FiniteQuotient
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
attribute [local instance] Ordered.scalars Fibre.MF.scalars local_ring noeth
attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars MarkedData.ambient
  MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

open ResidueDual ResidueDual.Series PeifferBar.Adjoined.Modifying
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre

namespace MarkedData
variable (T : MarkedData c) (base : Block.RootCondition K)


open PeifferBar IsLocalRing
local notation "R₀" => Local.BaseRing c


local notation "q₀" => build (Disk.separated c)

theorem time_complete (c : K) : IsAdicComplete (maximalIdeal (Local.BaseRing c))
    (Local.BaseRing c) := by
  have h := Affine.complete_germ c
  rw [eq_maximalIdeal (Affine.germ_maximal c)] at h
  exact h

theorem time_finite : Module.Finite R₀ T.M := T.regularity.1
attribute [local instance] time_complete time_finite

abbrev timeHull (c : K) := Matlis.Hull.build (Model.residual c)

abbrev TimeStacks := (T.timeLift base).Stacks (timeHull c)

def timeLD (s : T.TimeStacks base) : T.LD base :=
  (((T.timeLift base).applyCitation (timeHull c) s).completed (Model.residual c)).localInput

theorem time_seed (s : T.TimeStacks base) : (T.timeLD base s).seed = (timeHull c).seed := rfl

theorem time_slot (s : T.TimeStacks base) (v : Fibre.Frame.ExtTarget (T.chosen base).φ q₀) :
    letI := Fibre.Frame.reducedScalars (T.chosen base).φ q₀
    ∀ (n : ℕ) (x : Red K (Disk.Quot c)),
      (T.timeLD base s).ld v (Parameter.slot (k:=K) n x) =
        ((T.timeLift base).applyCitation (timeHull c) s).duality
          (AdicCompletion.of (maximalIdeal R₀) (Fibre.Frame.ExtTarget (T.chosen base).φ q₀) v)
          (CechSupport.Loc.layer (Local.time c) (Red K (Disk.Quot c)) n x) := by
  letI := Fibre.Frame.reducedScalars (T.chosen base).φ q₀
  intro n x
  exact ((T.timeLift base).applyCitation (timeHull c) s).fraction (Model.residual c) v n x

def timeCited (i : T.AR base) (s : T.TimeStacks base) :
    (T.chosen base).U.input (T.chosen base).φ :=
  T.cited base i (T.timeLD base s)

#print axioms time_complete
#print axioms time_finite
#print axioms timeHull
#print axioms TimeStacks
#print axioms timeLD
#print axioms time_seed
#print axioms time_slot
#print axioms timeCited
end MarkedData
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
