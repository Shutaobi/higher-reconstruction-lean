import HigherReconstruction.IOCoefficient
import HigherReconstruction.D5GeoKernelRaised

/-!
# Recover the actual H¹ class from the chosen degree-two cycle and give both inverse equations
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)


open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

theorem preimage_pair {X Y Z : Type u} (f : X → Y) (g : Y → Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (z : Z) :
    ∃ x, z = g (f x) := by
  obtain ⟨x,h⟩ := hg.comp hf z
  exact ⟨x,h.symm⟩

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

namespace Side
variable {A G} (i : A.Side G)
  (s : (balanced ((C R M).data k)).Choice)

def raiseClass :
    LinearMap.ker (balanced ((C R M).data k)).bd ≃ₗ[k] COS.H i.L 1 := by
  letI := A.active
  exact BarRead.raised ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path)

theorem raise_eq (x : LinearMap.ker (balanced ((C R M).data k)).bd) :
    letI := A.active
    i.raiseClass x =
      multiply (cls i.L 2 i.comparisons.period.y)
        (i.booth.xi.onH (-1) (BarRead.negative ((C R M).data k) x)) rfl := by
  letI := A.active
  exact BarRead.raised_apply ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path) x

theorem invert (x : LinearMap.ker (balanced ((C R M).data k)).bd) :
    letI := A.active
    multiply (cls i.L (-2) i.comparisons.period.x) (i.raiseClass x) rfl =
      i.booth.xi.onH (-1) (BarRead.negative ((C R M).data k) x) ∧
    multiply (i.raiseClass x) (cls i.L (-2) i.comparisons.period.x) rfl =
      i.booth.xi.onH (-1) (BarRead.negative ((C R M).data k) x) := by
  letI := A.active
  exact ⟨BarRead.raised_left ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path) x,
    BarRead.raised_right ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path) x⟩

theorem as_odd (x : LinearMap.ker (balanced ((C R M).data k)).bd) :
    (A.orbit G i.path).project 1 (i.raiseClass x) = i.odd x := by
  letI := A.active
  exact BarRead.raised_project ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path) x

def unroll (x : G.F.ZU k) : COS.H i.L 1 :=
  i.path.equiv 1 ((Roll.classesU k G.F (i:=1) rfl).q x)

theorem represented (x : LinearMap.ker (balanced ((C R M).data k)).bd) :
    ∃ v : G.F.ZU k, i.raiseClass x = i.unroll v :=
  preimage_pair (Roll.classesU k G.F (i:=1) rfl).q (i.path.equiv 1)
    (Roll.classesU k G.F (i:=1) rfl).onto (i.path.equiv 1).surjective (i.raiseClass x)

theorem odd_eq (x : LinearMap.ker (balanced ((C R M).data k)).bd) (v : G.F.ZU k)
    (e : i.raiseClass x = i.unroll v) :
    i.odd x = (Roll.models ((G.U.even k).transport φ₀) (Graded.path i.path)).odd.q v := by
  rw [← i.as_odd,e]
  rfl

#print axioms raise_eq
#print axioms invert
#print axioms as_odd
#print axioms represented
#print axioms odd_eq
end Side
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

