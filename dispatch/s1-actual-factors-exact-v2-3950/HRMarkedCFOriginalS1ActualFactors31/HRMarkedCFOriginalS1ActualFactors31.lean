import HigherReconstruction.HRMarkedCFOriginalS1ProductBlock31
import HigherReconstruction.HRMarkedCFOriginalS1ActualRowOrder31
import HigherReconstruction.HRMarkedCFOriginalS1ActualPlanarGraph31

/-! Actual S1 factors, including the original selected rows on the
genuine planar unit-shape domain and the original same contracted
outside labels. The displayed signed product is derived internally.
No restriction, measure identity or vanishing theorem is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
variable (L : Fin A.card ≃ ↥A) (idx : Axes A.card ≃ ↥(internal G A ∅))
  (outIdx : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ CFOriginalS1OutsideArcs31 A G)
  (axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 A m)
set_option maxHeartbeats 1640000

def cfOriginalS1OuterEntry31 (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1OutsideVertex31 A m → K × K)
    (e : Arc b m) (j : Fin (CFOriginalS1OuterArity31 (m:=m) A)) : K :=
  let s := cfOriginalS1DecodeOuter31 A (.inl e.1)
  let t := cfOriginalS1DecodeOuter31 A e.2
  cfRealAmbientProp31 (Q s) (Q t) (dQ j s) (dQ j t)

def cfOriginalS1ContractedRows31 (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1OutsideVertex31 A m → K × K) :
    Matrix (Fin (CFOriginalS1OuterArity31 (m:=m) A)) (Fin (CFOriginalS1OuterArity31 (m:=m) A)) K :=
  Matrix.of fun i j => cfOriginalS1OuterEntry31 A Q dQ (outIdx i).val.val j

theorem cfOriginalS1BoundaryOuterMatrix_read31
    (P : ↥A → K × K) (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dP : Axes A.card → ↥A → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1OutsideVertex31 A m → K × K) :
    cfOriginalS1BoundaryOuterMatrix31 A G P Q dP dQ
      (cfOriginalS1ActualRowOrder31 A G idx outIdx).symm axes =
      cfOriginalS1ContractedRows31 A G outIdx Q dQ := by
  ext i j
  let e := (outIdx i).val
  have he : ¬ (e.val.1 ∈ A ∧ inside A ∅ e.val.2) := fun he =>
    (outIdx i).property (Finset.mem_filter.mpr ⟨e.property,he⟩)
  change cfOriginalS1BoundaryEdge31 A
    (fun v => (P v,Sum.elim (fun c => dP c v) (fun _ => 0) (axes (axes.symm (.inr j)))))
    (fun v => (Q v,Sum.elim (fun _ => 0) (fun c => dQ c v) (axes (axes.symm (.inr j))))) e.val =
      cfOriginalS1OuterEntry31 A Q dQ e.val j
  rw [axes.apply_symm_apply,cfOriginalS1BoundaryEdge31,dif_neg he,
    cfOriginalS1RawEdge_outer_face31,cfOriginalS1OuterEntry31]
  rfl

theorem cfOriginalS1BoundaryInnerMatrix_read31 (u v : Fin A.card)
    (direction : CFOriginalPlaneUnitSlice31 K u v → Axes A.card → Fin A.card → K × K)
    (x : CFOriginalPlaneUnitSlice31 K u v)
    (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1OutsideVertex31 A m → K × K) :
    cfOriginalS1BoundaryInnerMatrix31 A G
      (fun i => x.val.val (L.symm i)) Q (fun j i => direction x j (L.symm i)) dQ
      (cfOriginalS1ActualRowOrder31 A G idx outIdx).symm axes =
      rows (cfOriginalS1ActualUnitFrame31 A u v direction) (cfOriginalS1ActualInsideGraph31 A G L idx) x := by
  ext i j
  change cfOriginalS1BoundaryEdge31 A
    (fun p => (x.val.val (L.symm p),
      Sum.elim (fun c => direction x c (L.symm p)) (fun _ => 0) (axes (axes.symm (.inl j)))))
    (fun p => (Q p,Sum.elim (fun _ => 0) (fun c => dQ c p) (axes (axes.symm (.inl j))))) (idx i).val = _
  rw [axes.apply_symm_apply]
  exact (cfOriginalS1ActualUnitFrame_parentRows31 A G L idx u v direction (fun q => (Q q,0)) x i j).symm

theorem cfOriginalS1ActualFactors_read31 (u v : Fin A.card)
    (direction : CFOriginalPlaneUnitSlice31 K u v → Axes A.card → Fin A.card → K × K)
    (x : CFOriginalPlaneUnitSlice31 K u v)
    (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1OutsideVertex31 A m → K × K) :
    (cfOriginalS1BoundaryMatrix31 A G
      (fun i => x.val.val (L.symm i)) Q (fun j i => direction x j (L.symm i)) dQ axes).det =
      (Equiv.Perm.sign (axes.symm.trans (cfOriginalS1ActualRowOrder31 A G idx outIdx).symm) : ℤ) *
        (density (cfOriginalS1ActualUnitFrame31 A u v direction) (cfOriginalS1ActualInsideGraph31 A G L idx) x *
          (cfOriginalS1ContractedRows31 A G outIdx Q dQ).det) := by
  have h := cfOriginalS1BoundaryMatrix_factor31 A G (fun i => x.val.val (L.symm i)) Q
    (fun j i => direction x j (L.symm i)) dQ (cfOriginalS1ActualRowOrder31 A G idx outIdx).symm axes
    (cfOriginalS1ActualRowOrder_case31 A G idx outIdx)
  rw [cfOriginalS1BoundaryInnerMatrix_read31 A G L idx outIdx axes u v direction x Q dQ,
    cfOriginalS1BoundaryOuterMatrix_read31] at h
  exact h

#print axioms cfOriginalS1BoundaryOuterMatrix_read31
#print axioms cfOriginalS1BoundaryInnerMatrix_read31
#print axioms cfOriginalS1ActualFactors_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
