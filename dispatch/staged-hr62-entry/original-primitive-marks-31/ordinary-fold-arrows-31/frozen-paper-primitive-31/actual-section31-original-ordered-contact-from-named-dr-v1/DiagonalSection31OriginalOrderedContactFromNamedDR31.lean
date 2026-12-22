import HigherReconstruction.DiagonalSection31CFActualSelectedContactFromReturns31
import HigherReconstruction.DiagonalSection31DROriginalNativeEvenTaylorFlatWitness31
import HigherReconstruction.DiagonalSection31DROriginalHochFixedOddModels31
import HigherReconstruction.DiagonalSection31DROriginalFixedStrictPointCompare31
import HigherReconstruction.DiagonalSection31SelectedPrimitiveRoute31
import HigherReconstruction.DiagonalSelectedComplexCall
import HigherReconstruction.DiagonalSection31ActualBareOddGeometryPath31
import HigherReconstruction.DiagonalSection31CFActualEvenCompletedDG31

/-! The original recovered pair, with the named external DR theorem
asked only on its two actual required all-simplex arrows. The weighted
Taylor arrow is the selected CF flow after the original scalar extension;
the fixed-to-odd arrow is needed only in the odd parity case. -/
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
open Stage.Shift Stage.Shift.Homogeneous.Simplex

universe z w w'
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  {K : Type z} [Field K] [LinearOrder K]

/-- Same original named DR inverse, not an MC component hypothesis. Its
all-positive-tail quasi condition is independent of the parity path. -/
def OriginalSelectedTaylorDR31 (D : Data h I J) (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l)) : Prop :=
  let P := D.ordered h
  let o := fixedLabels D.residual
  let A := μ.changeScalar scalar
  let T := (Cubic.selected A o P).flow (hW D.residual)
  let law : A5 A o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
  let cfg : Unsuspend.PropositionA5 A o P := (Unsuspend.dictionary A o P).mpr law
  let d := (Stage.Shift.dg_iff T o).mpr
    (printedCFActualEvenCompletedDG31 A o P (hW D.residual) cfg)
  Nonempty (DR.Simplicial.Inverse (nativeTaylorFlatMap31 o T d.1 d.2))

/-- Only the original fixed inclusion needs a simplicial inverse for
reflection of a given odd path. The restriction to even is used forward. -/
def OriginalSelectedOddDR31 (D : Data h I J) : Prop :=
  D.o.isSome = true →
    Nonempty (DR.Simplicial.Inverse (originalFixedToOddMCMap31 (D.ordered h) (width D.residual)))

theorem from_ordered_complex_from_named_dr31 (D : Data h I J) (E : Data h I' J')
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (P' : Palette h E.residual)
    (crossing : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dTaylor : D.OriginalSelectedTaylorDR31 μ scalar cf)
    (dOdd : D.OriginalSelectedOddDR31)
    (r : D.Recovered E) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  obtain ⟨rank,parity,sp,d,sq,e,z⟩ := r
  rw [← parity] at z
  let P := D.ordered h
  let o := fixedLabels D.residual
  let A := μ.changeScalar scalar
  let C := Cubic.selected A o P
  let T := C.flow (hW D.residual)
  have law : A5 A o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
  have cfg : Unsuspend.PropositionA5 A o P := (Unsuspend.dictionary A o P).mpr law
  let cert := (Stage.Shift.dg_iff T o).mpr
    (printedCFActualEvenCompletedDG31 A o P (hW D.residual) cfg)
  have hTaylor : Nonempty (DR.Simplicial.Inverse (nativeTaylorFlatMap31 o T cert.1 cert.2)) :=
    dTaylor
  obtain ⟨F⟩ := nativeEvenTaylorFlatWitness31 o T cert.1 cert.2 hTaylor
  have rTaylor : Nonempty (DR.Sketch.Return
      (X:=DR.weighted h o (width D.residual)) (Y:=DR.arrays P .even (width D.residual:ℤ))
      (DR.push T cert.1 cert.2)) :=
    DR.Simplicial.realize F.source F.target F.arrow F.equivalence _ F.vertex
  obtain ⟨rt⟩ := rTaylor
  have p₀ : (C.geometry.family P).A4 := C.program.pure_a4_of_mc
    (large D.residual) (law.mc (hW D.residual))
  have p₁ : (C.geometry.family P').A4 := C.geometry.polarized_by_rank P P' rank p₀
  obtain ⟨q⟩ := (C.geometry.family P).selected_route_of_residual_zigzag31
    (C.geometry.family P') p₀ p₁ sp d sq e z crossing cmp
  have hf := d.cubic sp
  have hg := e.cubic sq
  have h3 : 3 < width D.residual := by
    have bound := large D.residual
    omega
  refine ⟨rank,parity,?_⟩
  cases hp : D.o.isSome with
  | false =>
    rw [hp] at q
    let L := (((C.geometry.family P).source D.h hf).even_input
      ((C.geometry.family P').source E.h hg) q).even.toStrict
    have link : LinearRoof.Linked P P' ((C.geometry.family P).actual D.h)
        ((C.geometry.family P').actual E.h) (width D.residual:ℤ) L :=
      bare_even _ _ p₀ p₁ hf hg cos q (large D.residual)
    have ev := link.2.2
    rw [C.geometry.endpoint] at ev
    exact printedCFActualEvenPathContactFromReturn31 A o P (hW D.residual) h3
      L cert.1 cert.2 rt hf hg ev
  | true =>
    rw [hp] at q
    obtain ⟨iOdd⟩ := dOdd hp
    have rOdd : Nonempty (DR.Sketch.Return
        (X:=DR.arrays P .fixed (width D.residual:ℤ)) (Y:=DR.arrays P .odd (width D.residual:ℤ))
        (DR.straight (inclusion_DR P (width D.residual:ℤ)))) :=
      DR.Simplicial.realize (originalFixedHochMCModel31 P (width D.residual))
        (originalOddHochMCModel31 P (width D.residual))
        (originalFixedToOddMCMap31 P (width D.residual)) iOdd
        (DR.straight (inclusion_DR P (width D.residual:ℤ)))
        (fun u => (originalFixedToOddMCMap_point31 P (width D.residual) u).symm)
    obtain ⟨ro⟩ := rOdd
    have j := actualBareOddGeometryPath31 C.geometry P P' p₀ p₁ hf hg cos q
      (large D.residual)
    exact printedCFActualOddPathContactFromReturns31 A o P (hW D.residual) h3
      _ cfg cert.1 cert.2 rt ro hf hg j

#print axioms OriginalSelectedTaylorDR31
#print axioms OriginalSelectedOddDR31
#print axioms from_ordered_complex_from_named_dr31

end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
