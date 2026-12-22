import HigherReconstruction.HR67OriginalRawChosenFirstLengthQuotientEquiv
import HigherReconstruction.HR67GZOriginalNativeShortSpan
import HigherReconstruction.HR67OriginalRawLengthOneBalanced

/-! In the actual first radical layer of the same F, forward letters
map to their original one-letter coordinate vectors. These reads
span the layer. They do not assert equality to an independently
prescribed basis. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg Moser PCDual.GZ.AdicRadical
open scoped Classical BigOperators
universe u
variable {k R M J : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => Ideal.Quotient.mkₐ k ((radical Λ)^2)
local notation "X" => (C R M).data k
local notation "Jet₁" => (JetQuotient.Jet (pathLength (q:=PCDual.GZ.gamma q)) k 1)
variable (F : (Raw.forget (Canonical.start R X)).data.Hom (Raw.forget (E.differential.pc none)).data)

private theorem originalRawChosenForward_aug_zero (j : J) :
    D.pcRead (F.f.f (nativeOriginalLengthOne (k:=k) q j)) = 0 := by
  funext i
  change originalRawChosenPCRead D E F (nativeOriginalLengthOne (k:=k) q j) i = 0
  rw [originalRawChosenPCRead_emptyCoordinate D E F,nativeOriginalLengthOne_coeffs]
  simp [originalNativeEmptyPath,single]

def originalRawChosenForward (j : J) : ↥D.originalArrowLayer :=
  originalRawLengthOneRead D F j (originalRawChosenForward_aug_zero D E F j)

variable [Fintype J] (W : Series k J) (normal : Normal q W)
  (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
  (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
local notation "e₁" => (originalRawChosenFirstLengthQuotientEquiv D E W normal rev timeRows F)

theorem originalRawChosenForward_jet (j : J) :
    (e₁ (originalRawChosenForward D E F j).val : Jet₁) =
      Pi.single (originalNativeShortForward q j) (1:k) := by
  let y := nativeOriginalLengthOne (k:=k) q j
  have hdeg : homogeneous 0 (chart.values y) := by
    rw [show chart.values y = single (q:=q) (q.src j) [PCDual.GZ.original j] from
      nativeOriginalLengthOne_coeffs q j]
    exact atom_grade (q:=Γq) (q.src j) [PCDual.GZ.original j]
  let z := nativeGZZeroCycle E (degreeProjection 0 (chart.values y))
  have hv : z.val = y := by
    change chart.values.symm (extendLinear 0 (degreeProjection 0 (chart.values y))) = y
    rw [extend_project 0 hdeg,LinearEquiv.symm_apply_apply]
  change (e₁ (q₂ ((Canonical.presentation R X).E.symm (F.f.f y))) : Jet₁) = _
  rw [originalRawChosenFirstLengthQuotientEquiv_mk]
  have hh := originalRawChosenFirstLengthCut_class E W normal rev timeRows F z
  rw [hv] at hh
  refine hh.trans ?_
  rw [show chart.values y = atom (k:=k) (q:=Γq) (q.src j) [PCDual.GZ.original j] from
    nativeOriginalLengthOne_coeffs q j]
  exact originalNativeShortForward_cut_atom q j

theorem originalRawChosenForward_spans (z : ↥D.originalArrowLayer) :
    let y : Jet₁ := e₁ z.val
    z = ∑ j : J, y (originalNativeShortForward q j) • originalRawChosenForward D E F j := by
  let f : Q →ₗ[k] Jet₁ := (e₁).toLinearEquiv.toLinearMap
  let y : Jet₁ := f z.val
  have hzero (i : Option Unit) : y (originalNativeShortEmpty q i) = 0 := by
    obtain ⟨r,hr,he⟩ := D.originalArrowLayer_lift z.val z.property
    obtain ⟨x,rfl⟩ := originalRawChosenZeroArrayValue_surjective E F r
    change (e₁ z.val : Jet₁) (originalNativeShortEmpty q i) = 0
    rw [← he,originalRawChosenFirstLengthQuotientEquiv_mk,originalRawChosenFirstLengthCut_value]
    have h : D.π (originalRawChosenZeroArrayValue E F x) = 0 := by
      change originalRawChosenZeroArrayValue E F x ∈ RingHom.ker D.π.toRingHom
      rw [D.kernel]
      exact hr
    rw [originalRawChosenZeroArrayValue_augment D E F] at h
    exact congrFun h i
  change z = ∑ j : J, y (originalNativeShortForward q j) • originalRawChosenForward D E F j
  apply Subtype.ext
  apply (e₁).injective
  change f (D.originalArrowLayer.subtype z) =
    f (D.originalArrowLayer.subtype (∑ j : J,
      y (originalNativeShortForward q j) • originalRawChosenForward D E F j))
  calc
    _ = y := rfl
    _ = ∑ j : J, y (originalNativeShortForward q j) •
        (Pi.single (originalNativeShortForward q j) (1:k) : Jet₁) :=
      originalNativeShort_positive_span q y hzero
    _ = _ := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_smul]
      change _ = y (originalNativeShortForward q j) •
        (e₁ (originalRawChosenForward D E F j).val : Jet₁)
      rw [originalRawChosenForward_jet]

#print axioms originalRawChosenForward_jet
#print axioms originalRawChosenForward_spans
end HigherReconstruction.FiniteQuotient.Recognition
end
