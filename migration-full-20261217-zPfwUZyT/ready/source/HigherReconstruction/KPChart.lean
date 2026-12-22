import HigherReconstruction.KPShift
import HigherReconstruction.HHBarCharHyperComparison
import HigherReconstruction.HHBarCharHExtCompare

/-! §3.2: actual full, unshortened coordinate directions and a specified
Koszul splitting. This operates before any reduction to a residual model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita HHPrimitive
open Axis.MatrixBar.FirstJet
universe u
set_option maxRecDepth 5600
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type u} [Field k] {I : Type u} [Fintype I] [DecidableEq I]
  {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
  {F : P k I} {b : I → P k I}

/-- No odd-square or Knörrer reduction: this *ordinary* model uses all
the variables on which the given equation and marked point are defined. -/
theorem full_probe (hb : Splits F b) :
    PointRecovery.Morita.Zigzag (HExt.model b false) ((free F).dg.atLabel (point hb)) := by
  let E := Axis.Hyper.Differential.ordinaryIso hb
  exact .right E.arrow E.quasi


#print axioms full_probe
namespace Singularity
/-- Same named BRTV/Orlov and PV inputs as Comparison, but not requiring
the variables and splitting to have been produced by a polar normalizer. -/
structure FullSource (s : Fibre k R F) (S : Singularity k R) where
  orlov : Orlov s S (ordinary F)
  coker : orlov.Entry
  pv : Koszul s S

namespace FullSource
variable {s : Fibre k R F} {S : Singularity k R} (U : FullSource s S)
  (nz : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

omit [DecidableEq I] in
theorem closed (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    Table.Karoubi.closed (free F).dg :=
  Projector.closed (algebraMap k (P k I)) ((Fibre.max_iff _).mp
    (Ideal.pow_le_self (by decide : 2 ≠ 0) h))

def through (U : FullSource s S) (nz : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    Route (free F) S.model :=
  ((ordinary F).raw (closed h)).trans
    ((U.orlov.forward (affine nz)).symm.trans (Route.identityLeg S.model))

theorem marks : (U.through nz h).carries (point hb) S.residue := by
  exact ⟨_,(ordinary F).raw_at (closed h) _,
    _,U.orlov.by_entry U.coker (affine nz) _,
    Route.identifies (U.pv (parameters k I) nz h _ hb)⟩

include U nz h in
theorem eligible : S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg :=
  ⟨Table.Hull.pre S.residue ((U.through nz h).pre.mp (Slice.pre _ _)),
   Table.Hull.closed ((U.through nz h).karoubi.mp (closed h)) _⟩

include U nz h hb in
theorem alive : S.supported.dg.ident S.marked ≠ 0 := by
  apply ((U.through nz h).unit_alive (U.marks nz h hb)).mp
  exact FibreSize.alive hb (minimal_split hb (nonlinear_origin h))

include U nz h hb in
theorem finite_mark (n : ℤ) :
    FiniteDimensional k (S.supported.dg.Hom S.marked S.marked n) :=
  ((U.through nz h).fin (U.marks nz h hb) n).mp (FibreSize.finite hb (point hb) n)

include U nz h hb in
theorem full_right :
    Nonempty (COS.Zigzag (Assemble.dg (HExt.model b false))
      (Assemble.dg (S.supported.dg.atLabel S.marked))) := by
  have z := Assemble.pointed (U.through nz h) (U.marks nz h hb)
  exact ⟨(Assemble.assembled (full_probe hb)).some.concat z.some⟩

#print axioms closed
#print axioms through
#print axioms marks
#print axioms eligible
#print axioms alive
#print axioms finite_mark
#print axioms full_right
end FullSource
end Singularity
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
