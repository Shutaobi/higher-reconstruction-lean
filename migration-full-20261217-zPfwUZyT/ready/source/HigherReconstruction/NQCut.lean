import HigherReconstruction.NQLive
import HigherReconstruction.MSLeg

/-! Recover only the closed-point subcategory for arbitrary nonfree MCM. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG
set_option maxRecDepth 15000
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 225000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]

open Characteristic.K.HExt.Polar
attribute [local instance] Original.add Original.mod Original.finite
  Common.add Common.mod Common.finite

namespace Original
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)

abbrev point := a.Γ (R ⧸ maximalIdeal R)

theorem support_eq : a.rep.nf a.point = {maximalIdeal R} := by
  let D := E.split m
  let e := E.chart m
  let x := a.common.marked
  let J : Split.Direct.Representatives x.singular := {
    O := a.sg.O
    L := a.sg.G
    z := a.sg.B
    x := a.point
    rep := a.rep
    at_point := x.original
    sign := x.cones
    stable := a.stable
    order := a.order }
  let Z : BRTV.Singularity.FullSource (BRTV.Source.presentation D e) x.singular :=
    ⟨x.orlov,x.coker,x.pv⟩
  exact J.marked_support Z (D.preserves_nonzero (E.split_nz m)) D.normalized.chart.h
    D.normalized.full_splits

theorem contains_point (n : ¬Module.Free R M) :
    a.sg.G.thickOf (a.f a.Q) a.point := by
  letI := (BRTV.Source.presentation (E.split m) (E.chart m)).noetherian
  apply (a.order _ _).mpr
  rw [a.support_eq]
  exact Set.singleton_subset_iff.mpr
    (Support.Cover.closed_nonfree (a.component.column_live a.stable a.order n))

def restrict_column (n : ¬Module.Free R M) :
    Cat.Path (a.sg.B.full (a.sg.G.thickOf (a.f a.Q))).world.finite
      (Cat.closedWorld a.sg a.point) := by
  let s := BRTV.Source.presentation (E.split m) (E.chart m)
  letI := s.noetherian
  letI := s.residue_finite (E.split m).normalized.chart.h
  have e (X : Subtype (a.sg.G.thickOf (a.f a.Q))) :
      (a.sg.G.full (a.sg.G.thickOf (a.f a.Q))).FiniteEnd k X ↔ a.sg.G.thickOf a.point X.val := by
    change a.sg.G.FiniteEnd k X.val ↔ _
    rw [Cat.Rep.finite_support a.stable,a.order,a.support_eq]
  have t : ∀ Y, a.sg.G.thickOf a.point Y → a.sg.G.thickOf (a.f a.Q) Y :=
    fun _ h => Cat.thick_trans (a.contains_point n) h
  exact Cat.Path.step (a.sg.B.flatten e) (a.sg.B.flatten_quasi e t)

theorem recover_column (n : ¬Module.Free R M) (w : PeriodUnit a.component.endpoint (-2)) :
    Nonempty (Cat.Path (K.model (full ((C R M).data k))).Z.finite
      (Cat.closedWorld a.sg a.point)) := by
  obtain ⟨p,d⟩ := K.identify a.keller a.gen a.component.comparisonAt.source
  obtain ⟨j⟩ := p.localize_finite a.model _ d
  obtain ⟨q⟩ := a.component.universal.recover (a.component.comparisonAt.action w)
  exact ⟨j.symm.comp (q.path.finite.comp (a.restrict_column n))⟩

end Original
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.point
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.support_eq
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.contains_point
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.restrict_column
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.recover_column
