import HigherReconstruction.HHPeriodRoute
import HigherReconstruction.HHPeriodFlatten

/-!
# The closed-point dg categories inside the singularity category and thick(M)

The nonfreeness of M enters the nested statement only. In particular
no generator hypothesis on M in the ambient category is used.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsNoetherianRing R] [IsLocalRing R]
  {O : Type v} {C : Cat.{u} O} [Enriched k C]

namespace Rep

structure Geometry (ρ : Rep k R O) (C : Cat.{u} O) [Enriched k C] (K : O) where
  stable : ρ.StableEnd C
  order : ρ.Takahashi C
  residue : ρ.Residue K

variable {ρ : Rep k R O} {K M : O}
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

namespace Geometry

theorem finite_eq (g : ρ.Geometry C K) : C.FiniteEnd k = C.thickOf K :=
  funext (fun X => propext (cut g.residue g.order g.stable X))

def closed (g : ρ.Geometry C K) (B : DG k C) :
    Path B.world.finite (B.full (C.thickOf K)).world := by
  change Path (B.full (C.FiniteEnd k)).world _
  rw [g.finite_eq]
  exact .refl _

def nested (g : ρ.Geometry C K) (B : DG k C) (non : ¬ Module.Free R (ρ.T M)) :
    Path (B.full (C.thickOf M)).world.finite (B.full (C.thickOf K)).world :=
  let e := nested_cut (M:=M) g.residue g.order g.stable
  Path.step (B.flatten e) (B.flatten_quasi e (g.residue.subset g.order non))

variable {R' : Type u} [CommRing R'] [Algebra k R'] [IsNoetherianRing R'] [IsLocalRing R']
  [FiniteDimensional k (R' ⧸ IsLocalRing.maximalIdeal R')]
  {O' : Type v} {C' : Cat.{u} O'} [Enriched k C'] {ρ' : Rep k R' O'} {K' M' : O'}
  {B : DG k C} {B' : DG k C'}

def restricted (g : ρ.Geometry C K) (g' : ρ'.Geometry C' K')
    (p : Path B.world B'.world) :
    Path (B.full (C.thickOf K)).world (B'.full (C'.thickOf K')).world :=
  ((g.closed B).symm.comp p.finite).comp (g'.closed B')

def fromThick (g : ρ.Geometry C K) (g' : ρ'.Geometry C' K')
    (non : ¬ Module.Free R (ρ.T M)) (non' : ¬ Module.Free R' (ρ'.T M'))
    (p : Path (B.full (C.thickOf M)).world (B'.full (C'.thickOf M')).world) :
    Path (B.full (C.thickOf K)).world (B'.full (C'.thickOf K')).world :=
  ((g.nested B non).symm.comp p.finite).comp (g'.nested B' non')

end Geometry
end Rep
end Cat

end HigherReconstruction.Periodic
