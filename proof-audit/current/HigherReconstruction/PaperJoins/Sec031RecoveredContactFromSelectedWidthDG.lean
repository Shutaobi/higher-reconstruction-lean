import HigherReconstruction.DiagonalSelectedComplexCall

/-! Same original recovered primitive endpoints and real-to-target scalar map.
The sole CF-side premise is DG for THIS symmetrized complete even flow at
the one width used for this residual rank. No PropositionA5, no second
formality choice, no unmarked or mixed odd extension, no DR214 premise.
Does not claim a physical DG proof without the CF coordinate comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z w w'
variable {h l : Type} [Field h] [CharZero h] [Field l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data h I J) (E : Data h I' J')
  {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

/-- A single fixed-width, original filtered comparison suffices for both
parities. The right palette is chosen canonically, not added as a premise. -/
theorem original_recovered_contact_of_selected_width_dg31
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (dg : ((Cubic.selected (μ.changeScalar scalar) (fixedLabels D.residual) (D.ordered h)).flow
      (show 1 < width D.residual from lt_trans (by decide : (1:ℕ)<3) (hW D.residual))).DG
        (fixedLabels D.residual))
    (exists_model : Existence h D.residual)
    (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (r : D.Recovered E) : Contact D.h E.h := by
  obtain ⟨rank,parity,sp,b,sq,c,z⟩ := r
  rw [← parity] at z
  have common := ContactDescent.Small.original exists_model along b z
  have red : Reduced D.h E.h D.o.isSome D.reduced E.reduced :=
    ⟨rank,sp,b,sq,c,common⟩
  let P := D.ordered h
  let Q := E.ordered h
  let C := Cubic.selected (μ.changeScalar scalar) (fixedLabels D.residual) P
  have big : 3 < width D.residual := hW D.residual
  have hw : 1 < width D.residual := lt_trans (by decide : (1:ℕ)<3) big
  have d : (C.flow hw).DG (fixedLabels D.residual) := dg
  have s : (C.geometry.family P).A4 := by
    apply C.program.pure_a4_of_mc (large D.residual)
    intro f hf
    rw [← C.vertex hw hf big]
    exact (C.flow hw).takes_direct d (HigherReconstruction.OddRoof.DiscChart.Weight.source_point (fixedLabels D.residual) big hf)
  have t : (C.geometry.family Q).A4 :=
    C.geometry.polarized_by_rank P Q rank s
  obtain ⟨q⟩ := (C.geometry.family P).selected_route (C.geometry.family Q) s t red cmp
  obtain ⟨L,link,_⟩ := by_bare _ _ s t (b.cubic sp) (c.cubic sq) cos q dr (large D.residual)
  apply (C.flow hw).through_direct L dr' d (C.quasi hw) (large D.residual) (b.cubic sp) (c.cubic sq)
  rw [C.vertex hw (b.cubic sp) big, C.vertex hw (normalized_order L (c.cubic sq)) big]
  have path := link.2.2
  rw [C.geometry.endpoint] at path
  exact path

#print axioms original_recovered_contact_of_selected_width_dg31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
