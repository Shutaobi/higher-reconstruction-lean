import HigherReconstruction.DiagonalSelectedTwFlowHulls
/-!
# Ordered formality at the actual residual splittings
The normalized palettes are indexed only by the residual coordinates.
Feed the primitive zigzag directly on the transferred simple columns;
do not assume independence of choices of Koszul splitting.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked
open PointRecovery PointRecovery.Morita HHPrimitive HHBarMap
open FormalDiagonalHessian Axis.MatrixBar.FirstJet Axis.Residual Axis.Residual.Small
open Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {K : Type z} [Field K] [LinearOrder K] {l : Type} [Field l] [CharZero l]
variable {h I J I' J' : Type} [Field h] [CharZero h]
  [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  {A : Split h I J} {v : I → P h I} {T : Finset I}
  {B : Split h I' J'} {w : I' → P h I'} {U : Finset I'}
  (a : Marked A v T) (b : Marked B w U)
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 9200


include a b in
theorem from_primitive (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels A.residual) (A.normalized.ordered l))
    (P' : Palette h B.residual)
    (exists_model : Existence h A.residual)
    (along : Along h A.residual B.residual)
    (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : A.o.isSome = true → DRComponentInput h A.residual)
    (dr' : DR22 (A.normalized.ordered h) (fixedLabels A.residual) (width A.residual))
    (r : HExt.Match v A.y A.w A.o w B.y B.w B.o) :
    Contact A.h B.h := by
  obtain ⟨rank,parity,z⟩ := r
  let x := Layout.simple v A.y A.w A.o
  let y := Layout.simple w B.y B.w B.o
  have sp : DiagonalMixed.Splits A.h x := simple_split a.split
  have sq : DiagonalMixed.Splits B.h y := simple_split b.split
  have d : HExt.Deep x := deep_simple A.y a.shape
  have e : HExt.Deep y := deep_simple B.y b.shape
  change Zigzag (HExt.model x A.o.isSome) (HExt.model y B.o.isSome) at z
  rw [← parity] at z
  have common := ContactDescent.Small.original exists_model along d z
  have red : Reduced A.h B.h A.o.isSome x y := ⟨rank,sp,d,sq,e,common⟩
  let P := A.normalized.ordered h
  let V := μ.changeScalar scalar
  have law : A5 V (fixedLabels A.residual) P :=
    Unsuspend.Scalar.measured_A5_change (fixedLabels A.residual) scalar μ cf
  let C := Cubic.selected V (fixedLabels A.residual) P
  have p₀ : (C.geometry.family P).A4 := C.program.pure_a4_of_mc
    (large A.residual) (law.mc (hW A.residual))
  have p₁ : (C.geometry.family P').A4 := C.geometry.polarized_by_rank P P' rank p₀
  obtain ⟨q⟩ := (C.geometry.family P).selected_route (C.geometry.family P') p₀ p₁ red cmp
  obtain ⟨L,s,_⟩ := by_bare _ _ p₀ p₁ (d.cubic sp) (e.cubic sq) cos q dr (large A.residual)
  exact law.contact P' dr' L (d.cubic sp) (e.cubic sq) (large A.residual) s

#print axioms from_primitive
end HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked
end
