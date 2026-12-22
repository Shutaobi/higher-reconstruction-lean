import HigherReconstruction.D5GeoPointSymbols
import HigherReconstruction.FZFibre
import HigherReconstruction.D5GeoPointParameter

/-!
# Extract the point and its original labels directly from SurfaceData

The ordinary preprojective presentation is not an additional input.
Use the scalar reduction of the single common algebra at c=0 for every c.
Only its denominator-cleared MOV Hilbert formula is cited here.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
variable {c d : K} {A A' L L' : AlgebraDG K}



open HHPrimitive Simples Transfer Fibre.MF

open FiniteQuotient Transfer.GeometryMap Transfer.GeometryMap.Reduction
attribute [local instance] Fibre.MF.scalars local_ring noeth
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000
set_option maxRecDepth 6500

variable [CharZero K]

attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars MarkedData.ambient
  MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg

attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg
set_option maxHeartbeats 1600000

set_option maxHeartbeats 2400000


open PeifferBar PeifferBar.Adjoined
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000


open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
namespace ChosenSurface
attribute [local instance] Transfer.Fibre.residue
variable {U : Type u} [AddCommGroup U] [Module (Local.BaseRing c) U]
    [Module K U] [IsScalarTower K (Local.BaseRing c) U]
    [Module (S K) U] [IsScalarTower (S K) (Local.BaseRing c) U]
    {s : Symbols (Stable (Local.BaseRing c) U)}
    {A₀ : V → Type u} [∀ i, AddCommGroup (A₀ i)] [∀ i, Module (centralRing K) (A₀ i)]
    (h : SurfaceData s A₀) (a : McKayClass K A₀)
    (m : MOV.Hilbert (Transfer.Fibre.arrows (0:K)))
    (base : Block.RootCondition K)
set_option maxHeartbeats 4000000
set_option maxRecDepth 17500

/-- The cartan map is taken from the supplied SurfaceData, not re-picked
as a convenient algebra structure. Its parameter is intrinsically readable
*with these labels*, without a claim for unmarked completed algebras. -/
def cartan : Affine.Cartan K →+* Base K :=
  letI : Algebra (Affine.Cartan K) (Base K) := Classical.choose h
  algebraMap (Affine.Cartan K) (Base K)

omit [Module K U] [IsScalarTower K (Local.BaseRing c) U]
    [Module (S K) U] [IsScalarTower (S K) (Local.BaseRing c) U] in
theorem marked_arc :
    (∀ i j : Fin 5, i ≠ j →
      (cartan h (MvPolynomial.X i) - cartan h (MvPolynomial.X j) = 0 ↔ False) ∧
      (cartan h (MvPolynomial.X i) + cartan h (MvPolynomial.X j) = 0 ↔ Weyl.highest i j)) ∧
    (∀ d : K, cartan h = Affine.parameter d ↔ c = d) :=
  Affine.marked_parameter ((Classical.choose_spec h).1 : cartan h = Affine.parameter c)

def packet : MarkedData c where
  M := U
  s := s
  A := A₀
  data := h
  mckay := a
  P := Transfer.Fibre.Spec (0:K)
  D := Transfer.Fibre.arrows (0:K)
  p := Transfer.Fibre.presented (0:K)
  m := m

abbrev frame : MarkedComparison s A₀ (Transfer.Fibre.arrows (0:K)) :=
  (packet h a m).chosen base

theorem original :
    (packet h a m).W = (Standard.C (Local.BaseRing c) U).data K := rfl

local notation "T₀" => packet h a m
local notation "b₀" => frame h a m base
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre

/-- Three reads of exactly the same representative: the class of the
literal unary lift, its marked matrix-factorization projection, and the
central projection onto the named McKay component. -/
theorem read (z : MarkedData.Timed.BareSide T₀ base) (i : V) :
    let e := z.liftOrdinary (Disk.vertex (Weyl.diskArc (0:K)) i)
    let r := ((b₀).U.mf.cut (actual K)).flip.cycles ((b₀).z i)
    Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) U) (Standard.clip e) = s.vertex i ∧
    (T₀).diskLabel base ((Standard.C (Local.BaseRing c) U).read K e) =
      ((b₀).U.markedEven (b₀).φ).classes.q ((b₀).z i) ∧
    ((b₀).U.reducedEven.transport (b₀).θ).classes.q r = (Transfer.Fibre.arrows (0:K)).E i ∧
    (∀ v j, (b₀).e ((b₀).U.zeroFrame.act r v) j = if j=i then (b₀).e v j else 0) := by
  exact ⟨z.stable i,(z.disk i).trans ((b₀).disk i).symm,(b₀).middle i,(b₀).projects i⟩

#print axioms cartan
#print axioms marked_arc
#print axioms packet
#print axioms frame
#print axioms original
#print axioms read
end ChosenSurface
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
