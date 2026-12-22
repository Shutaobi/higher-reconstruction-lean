import HigherReconstruction.HRMarkedCFOriginalS1ContractedGraph31
import HigherReconstruction.HRMarkedCFOriginalS1ActualPlanarGraph31

/-! Complete actual S1 product-chart density for the simple outside
case. The unit normalization is anchored at the two points of an
actual first inside edge of this very graph. The outer chart is the
ordered fixed-i chart of the literal original contracted graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 160000

structure CFOriginalS1ChartFrame31 (K : Type z) [Field K]
    (A : Finset (Fin (b+1))) (G : Codim b m) where
  innerLabels : Fin A.card ≃ ↥A
  innerEdges : Axes A.card ≃ ↥(internal G A ∅)
  first : Axes A.card
  direction : CFOriginalPlaneUnitSlice31 K
      ((cfOriginalS1ActualInsideGraph31 A G innerLabels innerEdges).src first)
      ((cfOriginalS1ActualInsideGraph31 A G innerLabels innerEdges).dst first) →
    Axes A.card → Fin A.card → K × K
  outerLabels : Fin (b+1-A.card+1) ≃ CFOriginalS1OuterLabels31 A
  outerEdges : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ CFOriginalS1OutsideArcs31 A G
  outerAxes : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ Slot (b+1-A.card) m
  outerSimple : Function.Injective (cfOriginalS1ContractedEndpoints31 A G)
  parentAxes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 A m

namespace CFOriginalS1ChartFrame31
variable {A G} (D : CFOriginalS1ChartFrame31 K A G)

abbrev innerGraph : Edges A.card := cfOriginalS1ActualInsideGraph31 A G D.innerLabels D.innerEdges
abbrev inner : Type z := CFOriginalPlaneUnitSlice31 K (D.innerGraph.src D.first) (D.innerGraph.dst D.first)
abbrev innerFrame : Slice K A.card :=
  cfOriginalS1ActualUnitFrame31 A (D.innerGraph.src D.first) (D.innerGraph.dst D.first) D.direction
abbrev outerGraph : Graph (b+1-A.card) m :=
  cfOriginalS1ContractedGraph31 A G D.outerLabels D.outerEdges D.outerAxes D.outerSimple
abbrev outerVertex : Vertex (b+1-A.card) m ≃ CFOriginalS1OutsideVertex31 A m :=
  cfOriginalS1OuterVertexEquiv31 A D.outerLabels

def rowSign : K :=
  (Equiv.Perm.sign (D.parentAxes.symm.trans
    (cfOriginalS1ActualRowOrder31 A G D.innerEdges D.outerEdges).symm) : ℤ)

def innerDensity (x : D.inner) : K := density D.innerFrame D.innerGraph x

variable [LinearOrder K]

abbrev outer (_D : CFOriginalS1ChartFrame31 K A G) : Type z := OpenChart K (b+1-A.card) m

def outerDensity (y : D.outer) : K := (D.outerGraph.rows y.val).det

def factoredDensity (z : D.inner × D.outer) : K := D.innerDensity z.1 * D.outerDensity z.2

def originalDensity (z : D.inner × D.outer) : K :=
  (cfOriginalS1BoundaryMatrix31 A G
    (fun i => z.1.val.val (D.innerLabels.symm i))
    (fun i => point z.2.val (D.outerVertex.symm i))
    (fun j i => D.direction z.1 j (D.innerLabels.symm i))
    (fun j i => tangent (Pi.single (D.outerAxes j) (1:K)) (D.outerVertex.symm i)) D.parentAxes).det

theorem originalDensity_factor31 (z : D.inner × D.outer) :
    D.originalDensity z = D.rowSign * D.factoredDensity z := by
  have h := cfOriginalS1ActualFactors_read31 A G D.innerLabels D.innerEdges D.outerEdges D.parentAxes
    (D.innerGraph.src D.first) (D.innerGraph.dst D.first) D.direction z.1
    (fun i => point z.2.val (D.outerVertex.symm i))
    (fun j i => tangent (Pi.single (D.outerAxes j) (1:K)) (D.outerVertex.symm i))
  rw [cfOriginalS1ContractedGraph_det31 A G D.outerLabels D.outerEdges D.outerAxes D.outerSimple] at h
  exact h

#print axioms originalDensity_factor31
end CFOriginalS1ChartFrame31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
