import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeHomogeneousWordCoeff31
import HigherReconstruction.HHBarCharInject

/-! Actual native codomain of a fixed finite weighted row of original
faces, term by term in the same fibre. No uniform word bound or
recognition of an arbitrary raw untyped row is being used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


def originalPrismRawWeightedFaceSum31 (F : DiagonalBar.Prism.Family k (Index k T))
    (i : Bool) (rows : List (k × DiagonalBar.Prism.Path k (Index k T))) : MatrixBar.L k T :=
  (rows.map (fun u => u.1 • DiagonalBar.Prism.ev F i u.2)).sum

omit [CharZero k] in
private theorem originalPrismDecodeFaceList_mem31
    (S : Submodule k (ordinary k I)) (vs : List (MatrixBar.L k T))
    (h : ∀ v ∈ vs, decode k T v ∈ S) : decode k T vs.sum ∈ S := by
  induction vs with
  | nil =>
    rw [List.sum_nil, map_zero]
    exact S.zero_mem
  | cons x vs ih =>
    have hX : decode k T x ∈ S := h x (List.Mem.head _)
    have hY : decode k T vs.sum ∈ S :=
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.sum_cons, map_add]
    exact S.add_mem hX hY

private theorem originalPrismNativeSameFibreFaceVal31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (h : OriginalPrismNativeTypedPath31 M t i j q w) :
    ∃ v : (M.reduced (time j t) (time i t)).X (q + p + 1),
      v.val = decode k T (DiagonalBar.Prism.ev (z.co r) i w) := by
  obtain ⟨hStop, hW⟩ := originalPrismNativeTypedPath_grade_stop31 M t h
  subst j
  exact ⟨originalPrismNativeHomogeneousWordCoeff31 M ad p q z r i t w hW,
    originalPrismNativeHomogeneousWordCoeff_value31 M ad p q z r i t w hW⟩

def originalPrismNativeTypedFaceSum31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (rows : List (k × DiagonalBar.Prism.Path k (Index k T)))
    (hRows : ∀ u ∈ rows, OriginalPrismNativeTypedPath31 M t i j q u.2) :
    (M.reduced (time j t) (time i t)).X (q + p + 1) := by
  refine ⟨decode k T (originalPrismRawWeightedFaceSum31 (z.co r) i rows), ?_⟩
  change decode k T ((rows.map (fun u => u.1 • DiagonalBar.Prism.ev (z.co r) i u.2)).sum) ∈
    space k T (q + p + 1)
  apply originalPrismDecodeFaceList_mem31
  intro y hy
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
  obtain ⟨v, hv⟩ := originalPrismNativeSameFibreFaceVal31 M ad p q z r i j t u.2 (hRows u hu)
  rw [map_smul, ← hv]
  exact (space k T (q + p + 1)).smul_mem u.1 v.property

theorem originalPrismNativeTypedFaceSum_encode31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (rows : List (k × DiagonalBar.Prism.Path k (Index k T)))
    (hRows : ∀ u ∈ rows, OriginalPrismNativeTypedPath31 M t i j q u.2) :
    MatrixBar.encode (originalPrismNativeTypedFaceSum31 M ad p q z r i j t rows hRows) =
      originalPrismRawWeightedFaceSum31 (z.co r) i rows := by
  have h : decode k T (originalPrismRawWeightedFaceSum31 (z.co r) i rows) ∈ good k T (q + p + 1) :=
    (originalPrismNativeTypedFaceSum31 M ad p q z r i j t rows hRows).property
  exact MatrixBar.reencode h

#print axioms originalPrismRawWeightedFaceSum31
#print axioms originalPrismNativeTypedFaceSum31
#print axioms originalPrismNativeTypedFaceSum_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
