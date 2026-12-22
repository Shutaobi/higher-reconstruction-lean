import HigherReconstruction.MKOrigin
import HigherReconstruction.DiagonalBRTVConvention
import HigherReconstruction.DiagonalBRTVAdmitMatrix
import HigherReconstruction.PeifferAddGenerator
import HigherReconstruction.HHPeriodImage

/-!
# Actual finite representatives, shifts and cones in the marked enhancement

The table and the graded category are compared on exactly the two
inverse equations, retaining the chosen arrow of each cone. No choice
of a second triangulation, replacement of the residue field or
construction of a new Morita equivalence is used.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open PointRecovery.Morita
open DiagonalClasses (exacts)
universe u v
variable {k : Type u} [Field k] {O : Type v}
  {D : Cat.{u} O} [Enriched k D] (B : DG k D)
set_option maxRecDepth 5500
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

def shiftIso {X Y : O} {i : ℤ}
    (h : B.chain.table.Shift X Y i) : D.Iso X Y i := by
  let x := h.choose
  let y := h.choose_spec.choose
  have a : B.chain.table.comp (neg_add_cancel i) y x = B.chain.table.ident X :=
    h.choose_spec.choose_spec.1
  have b : B.chain.table.comp (add_neg_cancel i) x y = B.chain.table.ident Y :=
    h.choose_spec.choose_spec.2
  refine ⟨_,_,(B.gradeClass X Y i x).property,(B.gradeClass Y X (-i) y).property,?_,?_⟩
  · rw [← B.grade_comp (neg_add_cancel i),a]
    exact B.unitClass X
  · rw [← B.grade_comp (add_neg_cancel i),b]
    exact B.unitClass Y

def isoZero {X Y : O} (m : B.chain.table.Match X Y) : D.Iso X Y 0 :=
  B.shiftIso (i:=0) ⟨Table.degreeZero m.f,Table.degreeZero m.g,m.gf,m.fg⟩

theorem graded_shifts (pre : B.chain.table.Shifts) : D.Shifts := by
  intro X n
  obtain ⟨Y,h⟩ := pre X n
  exact ⟨Y,⟨B.shiftIso h⟩⟩

theorem graded_cones (pre : B.chain.table.Cones) (c : B.ConeConvention) :
    D.Cones := by
  intro X Y a ha
  obtain ⟨g,hg⟩ := (B.gradeClass X Y 0).surjective ⟨a,ha⟩
  obtain ⟨f,rfl⟩ := (exacts _ _).mkQ_surjective g
  obtain ⟨Z,h⟩ := pre X Y f
  have q := (c X Y Z f).mpr h
  rw [Table.degreeZero,hg] at q
  exact ⟨Z,q⟩

theorem graded_complete (h : Table.Karoubi.closed B.chain.table) : D.Complete := by
  intro Z p hp idm
  obtain ⟨e,he⟩ := (B.gradeClass Z Z 0).surjective ⟨p,hp⟩
  have idem : B.chain.table.comp (zero_add 0) e e = e := by
    apply (B.gradeClass Z Z 0).injective
    apply Subtype.ext
    rw [B.grade_comp,he]
    exact idm
  obtain ⟨A,j,t,a,b⟩ := h Z e idem
  refine ⟨A,_,_,(B.gradeClass A Z 0 j).property,(B.gradeClass Z A 0 t).property,?_,?_⟩
  · rw [← B.grade_comp (zero_add 0),a]
    exact B.unitClass A
  · rw [← B.grade_comp (zero_add 0),b,he]

end HigherReconstruction.Periodic.Cat.DG
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic FiniteQuotient
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 190000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I]
  {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)

local notation "P₀" => BRTV.Fibre.ofEquiv E.coords

include p in
/-- Any object has a representative in degree zero, with a finite
module taken from a genuine factorization of the original equation. -/
theorem actual_cover (y : Y.O) :
    ∃ V : (BRTV.free E.F).Obj, Nonempty
      (Y.G.Iso y (Γ ((P₀).cokernel V).M) 0) := by
  obtain ⟨V,m⟩ := p.cokernel_cover (p.includeΓ.obj y)
  let r := Route.forward p.inclusion
  have e (x : Y.O) : r.carries x (p.includeΓ.obj x) :=
    ⟨Table.Match.refl _ _⟩
  obtain ⟨a⟩ := r.reflects_pair (e _) (e y) m
  exact ⟨V,⟨Y.B.isoZero a.rev⟩⟩

include p in
theorem representatives : ExactImage.Covers R Y.G Γ := by
  intro y
  obtain ⟨V,h⟩ := p.actual_cover y
  exact ⟨((P₀).cokernel V).M,inferInstance,inferInstance,inferInstance,0,h⟩

include p in
theorem ready : Y.enhancement.dg.Pretriangulated := by
  have h₀ : Table.Karoubi.closed (BRTV.free E.F).dg := BRTV.Singularity.FullSource.closed E.sing
  have h₁ := (p.matrix.raw h₀).pre.mp (Slice.pre _ _)
  have h₂ := (p.orlov.forward (BRTV.affine E.nz)).pre.mpr h₁
  exact (Route.forward p.inclusion).pre.mpr h₂

include p in
theorem complete : Y.G.Complete := by
  have h₀ : Table.Karoubi.closed (BRTV.free E.F).dg := BRTV.Singularity.FullSource.closed E.sing
  have h₁ := (p.matrix.raw h₀).karoubi.mp h₀
  have h₂ := (p.orlov.forward (BRTV.affine E.nz)).karoubi.mpr h₁
  intro Z e he idm
  exact Y.B.graded_complete ((Route.forward p.inclusion).karoubi.mpr h₂) e he idm

include p in
theorem shifts : Y.G.Shifts := Y.B.graded_shifts p.ready.1

include p in
theorem cones (c : Y.B.ConeConvention) : Y.G.Cones :=
  Y.B.graded_cones p.ready.2 c

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Cat.DG.shiftIso
#print axioms HigherReconstruction.Periodic.Cat.DG.isoZero
#print axioms HigherReconstruction.Periodic.Cat.DG.graded_shifts
#print axioms HigherReconstruction.Periodic.Cat.DG.graded_cones
#print axioms HigherReconstruction.Periodic.Cat.DG.graded_complete
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.actual_cover
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.representatives
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.ready
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.complete
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.shifts
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.cones
