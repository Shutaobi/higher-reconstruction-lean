import D5GeoKMW4NativeSpecialization

/-!
The actual four-factor affine ambient over the marked native old v-chart.
The closed W4 presentation retains all original homogeneous ratios.  Its
ideal consists of the two redundant ratio equations together with the three
actual FourthPivot relators, inserted via ξ₃ = p₄, η₄ = q₄.  This is an exact
affine quotient on the entire chart, not just over the Pᵥ-unit locus, and it
does not assert that arbitrary completion commutes with taking a closure.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization

open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev W4NativeAmbientPoly := MvPolynomial W4ProjectiveRatio (VChart c i)
private abbrev W4NativeTwoPoly := MvPolynomial Bool (VChart c i)

private def keepVar : Bool → W4NativeAmbientPoly c i
  | false => MvPolynomial.X .xi3
  | true => MvPolynomial.X .eta4

def w4NativeKeep : W4NativeTwoPoly c i →+* W4NativeAmbientPoly c i :=
  MvPolynomial.eval₂Hom MvPolynomial.C (keepVar c i)

private def eliminateVar : W4ProjectiveRatio → W4NativeTwoPoly c i
  | .xi1 => MvPolynomial.X false * MvPolynomial.C (headFactor c i 1) *
      MvPolynomial.C (headFactor c i 2)
  | .xi2 => MvPolynomial.X false * MvPolynomial.C (headFactor c i 2)
  | .xi3 => MvPolynomial.X false
  | .eta4 => MvPolynomial.X true

def w4NativeEliminate : W4NativeAmbientPoly c i →+* W4NativeTwoPoly c i :=
  MvPolynomial.eval₂Hom MvPolynomial.C (eliminateVar c i)

private theorem keep_C (a : VChart c i) :
    w4NativeKeep c i (MvPolynomial.C a) = MvPolynomial.C a := by
  simp only [w4NativeKeep, MvPolynomial.eval₂Hom_C]
private theorem keep_X (j : Bool) :
    w4NativeKeep c i (MvPolynomial.X j) = keepVar c i j := by
  simp only [w4NativeKeep, MvPolynomial.eval₂Hom_X']
private theorem eliminate_C (a : VChart c i) :
    w4NativeEliminate c i (MvPolynomial.C a) = MvPolynomial.C a := by
  simp only [w4NativeEliminate, MvPolynomial.eval₂Hom_C]
private theorem eliminate_X (j : W4ProjectiveRatio) :
    w4NativeEliminate c i (MvPolynomial.X j) = eliminateVar c i j := by
  simp only [w4NativeEliminate, MvPolynomial.eval₂Hom_X']

private theorem w4_eliminate_keep_hom :
    (w4NativeEliminate c i).comp (w4NativeKeep c i) = RingHom.id (W4NativeTwoPoly c i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4NativeEliminate c i (w4NativeKeep c i (MvPolynomial.C a)) = MvPolynomial.C a
    rw [keep_C, eliminate_C]
  · intro j
    change w4NativeEliminate c i (w4NativeKeep c i (MvPolynomial.X j)) = MvPolynomial.X j
    rw [keep_X]
    cases j <;> simp only [keepVar, eliminate_X, eliminateVar]

def w4NativeXi1Rel : W4NativeAmbientPoly c i :=
  MvPolynomial.X .xi1 - MvPolynomial.X .xi3 * MvPolynomial.C (headFactor c i 1) *
    MvPolynomial.C (headFactor c i 2)
def w4NativeXi2Rel : W4NativeAmbientPoly c i :=
  MvPolynomial.X .xi2 - MvPolynomial.X .xi3 * MvPolynomial.C (headFactor c i 2)

def w4NativeExtraRatioIdeal : Ideal (W4NativeAmbientPoly c i) :=
  Ideal.span ({w4NativeXi1Rel c i, w4NativeXi2Rel c i} : Set (W4NativeAmbientPoly c i))

/-- Exact five-relation closed-chart ideal, written as two redundant ratios plus the old three. -/
def w4NativeClosedChartIdeal : Ideal (W4NativeAmbientPoly c i) :=
  w4NativeExtraRatioIdeal c i ⊔ Ideal.map (w4NativeKeep c i) (fourthPivotIdeal c i)

abbrev W4NativeClosedChart := W4NativeAmbientPoly c i ⧸ w4NativeClosedChartIdeal c i

def w4NativeClosedMk : W4NativeAmbientPoly c i →+* W4NativeClosedChart c i :=
  Ideal.Quotient.mk (w4NativeClosedChartIdeal c i)

def w4NativeAmbientEval : W4NativeAmbientPoly c i →+* FourthPivot c i :=
  (fourthPivotMk c i).comp (w4NativeEliminate c i)

private theorem w4_native_eliminate_xi1 : w4NativeEliminate c i (w4NativeXi1Rel c i) = 0 := by
  simp only [w4NativeXi1Rel, map_sub, map_mul, eliminate_X, eliminate_C, eliminateVar, sub_self]

private theorem w4_native_eliminate_xi2 : w4NativeEliminate c i (w4NativeXi2Rel c i) = 0 := by
  simp only [w4NativeXi2Rel, map_sub, map_mul, eliminate_X, eliminate_C, eliminateVar, sub_self]

private theorem w4_native_ambient_kills :
    w4NativeClosedChartIdeal c i ≤ RingHom.ker (w4NativeAmbientEval c i) := by
  refine sup_le ?_ ?_
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h
    · subst z
      apply RingHom.mem_ker.mpr
      change fourthPivotMk c i (w4NativeEliminate c i (w4NativeXi1Rel c i)) = 0
      rw [w4_native_eliminate_xi1, map_zero]
    · subst z
      apply RingHom.mem_ker.mpr
      change fourthPivotMk c i (w4NativeEliminate c i (w4NativeXi2Rel c i)) = 0
      rw [w4_native_eliminate_xi2, map_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change w4NativeKeep c i z ∈ RingHom.ker (w4NativeAmbientEval c i)
    apply RingHom.mem_ker.mpr
    change fourthPivotMk c i (w4NativeEliminate c i (w4NativeKeep c i z)) = 0
    have h := congrArg (fun F : W4NativeTwoPoly c i →+* W4NativeTwoPoly c i => F z)
      (w4_eliminate_keep_hom c i)
    change w4NativeEliminate c i (w4NativeKeep c i z) = z at h
    rw [h]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

def w4NativeClosedToPivot : W4NativeClosedChart c i →+* FourthPivot c i :=
  Ideal.Quotient.lift (w4NativeClosedChartIdeal c i) (w4NativeAmbientEval c i)
    (fun _ hz => RingHom.mem_ker.mp (w4_native_ambient_kills c i hz))

def w4NativePivotToClosed : FourthPivot c i →+* W4NativeClosedChart c i :=
  Ideal.Quotient.lift (fourthPivotIdeal c i) ((w4NativeClosedMk c i).comp (w4NativeKeep c i))
    (fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_right : Ideal.map (w4NativeKeep c i) (fourthPivotIdeal c i) ≤
        w4NativeClosedChartIdeal c i) (Ideal.mem_map_of_mem (w4NativeKeep c i) hz)))

private theorem closed_to_pivot_mk (z : W4NativeAmbientPoly c i) :
    w4NativeClosedToPivot c i (w4NativeClosedMk c i z) =
      fourthPivotMk c i (w4NativeEliminate c i z) := rfl

private theorem pivot_to_closed_mk (z : W4NativeTwoPoly c i) :
    w4NativePivotToClosed c i (fourthPivotMk c i z) =
      w4NativeClosedMk c i (w4NativeKeep c i z) := rfl

private theorem w4_native_closed_xi1 :
    w4NativeClosedMk c i (MvPolynomial.X .xi1) =
      w4NativeClosedMk c i (MvPolynomial.X .xi3 * MvPolynomial.C (headFactor c i 1) *
        MvPolynomial.C (headFactor c i 2)) := by
  have hm : w4NativeXi1Rel c i ∈ w4NativeExtraRatioIdeal c i :=
    Ideal.subset_span (by simp)
  have h : w4NativeClosedMk c i (w4NativeXi1Rel c i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_left : w4NativeExtraRatioIdeal c i ≤ w4NativeClosedChartIdeal c i) hm)
  simpa only [w4NativeXi1Rel, map_sub, sub_eq_zero] using h

private theorem w4_native_closed_xi2 :
    w4NativeClosedMk c i (MvPolynomial.X .xi2) =
      w4NativeClosedMk c i (MvPolynomial.X .xi3 * MvPolynomial.C (headFactor c i 2)) := by
  have hm : w4NativeXi2Rel c i ∈ w4NativeExtraRatioIdeal c i :=
    Ideal.subset_span (by simp)
  have h : w4NativeClosedMk c i (w4NativeXi2Rel c i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_left : w4NativeExtraRatioIdeal c i ≤ w4NativeClosedChartIdeal c i) hm)
  simpa only [w4NativeXi2Rel, map_sub, sub_eq_zero] using h

private theorem w4_native_closed_to_back :
    (w4NativeClosedToPivot c i).comp (w4NativePivotToClosed c i) = RingHom.id (FourthPivot c i) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro z
  change w4NativeClosedToPivot c i (w4NativePivotToClosed c i (fourthPivotMk c i z)) =
    fourthPivotMk c i z
  rw [pivot_to_closed_mk, closed_to_pivot_mk]
  exact congrArg (fun a : W4NativeTwoPoly c i => fourthPivotMk c i a)
    (congrArg (fun F : W4NativeTwoPoly c i →+* W4NativeTwoPoly c i => F z) (w4_eliminate_keep_hom c i))

private theorem w4_native_closed_back_to :
    (w4NativePivotToClosed c i).comp (w4NativeClosedToPivot c i) =
      RingHom.id (W4NativeClosedChart c i) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4NativePivotToClosed c i (w4NativeClosedToPivot c i
        (w4NativeClosedMk c i (MvPolynomial.C a))) = w4NativeClosedMk c i (MvPolynomial.C a)
    rw [closed_to_pivot_mk, pivot_to_closed_mk, eliminate_C, keep_C]
  · intro j
    change w4NativePivotToClosed c i (w4NativeClosedToPivot c i
        (w4NativeClosedMk c i (MvPolynomial.X j))) = w4NativeClosedMk c i (MvPolynomial.X j)
    rw [closed_to_pivot_mk, pivot_to_closed_mk, eliminate_X]
    cases j
    · simp only [eliminateVar, map_mul, keep_X, keep_C, keepVar]
      simpa only [map_mul] using (w4_native_closed_xi1 c i).symm
    · simp only [eliminateVar, map_mul, keep_X, keep_C, keepVar]
      simpa only [map_mul] using (w4_native_closed_xi2 c i).symm
    · simp only [eliminateVar, keep_X, keepVar]
    · simp only [eliminateVar, keep_X, keepVar]

/-- Same FourthPivot, as the closed quotient of the native original four-factor affine ambient. -/
def w4NativeClosedChartEquiv : W4NativeClosedChart c i ≃+* FourthPivot c i :=
  RingEquiv.ofRingHom (w4NativeClosedToPivot c i) (w4NativePivotToClosed c i)
    (w4_native_closed_to_back c i) (w4_native_closed_back_to c i)

theorem w4NativeClosedChartEquiv_onAmb (z : W4NativeAmbientPoly c i) :
    w4NativeClosedChartEquiv c i (w4NativeClosedMk c i z) = w4NativeAmbientEval c i z := rfl

theorem w4NativeAmbientEval_ker :
    RingHom.ker (w4NativeAmbientEval c i) = w4NativeClosedChartIdeal c i := by
  refine le_antisymm ?_ (w4_native_ambient_kills c i)
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change w4NativeClosedMk c i z = 0
  apply (w4NativeClosedChartEquiv c i).injective
  rw [w4NativeClosedChartEquiv_onAmb, map_zero]
  exact RingHom.mem_ker.mp hz

theorem w4NativeAmbientEval_surjective : Function.Surjective (w4NativeAmbientEval c i) := by
  intro z
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := w4NativeClosedChartIdeal c i)
    ((w4NativeClosedChartEquiv c i).symm z)
  use p
  rw [← w4NativeClosedChartEquiv_onAmb]
  exact (congrArg (w4NativeClosedChartEquiv c i) hp).trans (RingEquiv.apply_symm_apply _ _)

#print axioms w4NativeClosedChartEquiv
#print axioms w4NativeAmbientEval_ker
#print axioms w4NativeAmbientEval_surjective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
