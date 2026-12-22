import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerFirstSeparatorCoefficients21

/-! The signed first separator map on the original quotient
F_(n+1)/F_n. Read its actual next-length coefficients, apply
the original clean-word operation, and return via the same
inverse clean coordinates and the same quotient projection. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
private def lengthCoeffDescendThrough21 {R A L B : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L] [AddCommGroup B] [Module R B]
    (q : A →ₗ[R] L) (f : A →ₗ[R] B) (hs : Function.Surjective q)
    (hf : ∀ x y : A, q x = q y → f x = f y) : L →ₗ[R] B where
  toFun z := f (Classical.choose (hs z))
  map_add' z w := by
    let a := Classical.choose (hs z)
    let b := Classical.choose (hs w)
    let c := Classical.choose (hs (z+w))
    have ha : q a = z := Classical.choose_spec (hs z)
    have hb : q b = w := Classical.choose_spec (hs w)
    have hc : q c = z+w := Classical.choose_spec (hs (z+w))
    have hab : q (a+b) = z+w := (map_add q a b).trans (congrArg₂ (fun x y : L => x+y) ha hb)
    exact (hf c (a+b) (hc.trans hab.symm)).trans (map_add f a b)
  map_smul' r z := by
    let a := Classical.choose (hs z)
    let b := Classical.choose (hs (r • z))
    have ha : q a = z := Classical.choose_spec (hs z)
    have hb : q b = r • z := Classical.choose_spec (hs (r • z))
    have hr : q (r • a) = r • z := (map_smul q r a).trans (congrArg (fun w : L => r • w) ha)
    exact (hf b (r • a) (hb.trans hr.symm)).trans (map_smul f r a)

private theorem lengthCoeffDescendThrough_read21 {R A L B : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L] [AddCommGroup B] [Module R B]
    (q : A →ₗ[R] L) (f : A →ₗ[R] B) (hs : Function.Surjective q)
    (hf : ∀ x y : A, q x = q y → f x = f y) (x : A) :
    lengthCoeffDescendThrough21 q f hs hf (q x) = f x :=
  hf (Classical.choose (hs (q x))) x (Classical.choose_spec (hs (q x)))

variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

private theorem lengthCoeffOrigMk_surj21 (n : ℕ) :
    Function.Surjective (normalizedCobLengthLayerMk21 k u n) := by
  intro x
  exact Quotient.inductionOn x (fun a => ⟨a,rfl⟩)

private theorem lengthCoeffOrigMk_fibers21 (n : ℕ) (x y : normalizedCobLengthAtMost21 k u (n+1))
    (h : normalizedCobLengthLayerMk21 k u n x = normalizedCobLengthLayerMk21 k u n y) :
    normalizedCobLengthCoefficientRead21 u n x = normalizedCobLengthCoefficientRead21 u n y := by
  let q := normalizedCobLengthLayerMk21 k u n
  let f := normalizedCobLengthCoefficientRead21 (k:=k) u n
  have hz : q (x-y) = 0 := (map_sub q x y).trans (sub_eq_zero.mpr h)
  have hp : x-y ∈ normalizedCobLengthBelowInSucc21 k u n :=
    (normalizedCobLengthLayer_mk_eq_zero21 u n (x-y)).mp hz
  have he : LinearMap.ker f = normalizedCobLengthBelowInSucc21 k u n :=
    normalizedCobLengthCoefficientRead_ker21 (k:=k) u n
  have hk : x-y ∈ LinearMap.ker f := by rw [he]; exact hp
  exact sub_eq_zero.mp ((map_sub f x y).symm.trans (LinearMap.mem_ker.mp hk))

def normalizedCobLengthLayerCoeffView21 (n : ℕ) :
    normalizedCobLengthLayer21 k u n →ₗ[k] normalizedCobExactCoefficients21 k u n :=
  lengthCoeffDescendThrough21 (R:=k)
    (A:=↥(normalizedCobLengthAtMost21 k u (n+1)))
    (L:=normalizedCobLengthLayer21 k u n)
    (B:=↥(normalizedCobExactCoefficients21 k u n))
    (normalizedCobLengthLayerMk21 k u n)
    (normalizedCobLengthCoefficientRead21 (k:=k) u n)
    (lengthCoeffOrigMk_surj21 (k:=k) u n) (lengthCoeffOrigMk_fibers21 (k:=k) u n)

theorem normalizedCobLengthLayerCoeffView_mk21 (n : ℕ) (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerCoeffView21 u n (normalizedCobLengthLayerMk21 k u n x) =
      normalizedCobLengthCoefficientRead21 u n x :=
  lengthCoeffDescendThrough_read21 (R:=k)
    (A:=↥(normalizedCobLengthAtMost21 k u (n+1)))
    (L:=normalizedCobLengthLayer21 k u n)
    (B:=↥(normalizedCobExactCoefficients21 k u n))
    (normalizedCobLengthLayerMk21 k u n)
    (normalizedCobLengthCoefficientRead21 (k:=k) u n)
    (lengthCoeffOrigMk_surj21 (k:=k) u n) (lengthCoeffOrigMk_fibers21 (k:=k) u n) x

def normalizedCobLengthExactCoeffRealize21 (n : ℕ) :
    normalizedCobExactCoefficients21 k u n →ₗ[k] normalizedCobLengthAtMost21 k u (n+1) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let r : normalizedCobExactCoefficients21 k u n →ₗ[k] NormalizedBlockAlgebra21 k u :=
    E.symm.toLinearEquiv.toLinearMap.comp (normalizedCobExactCoefficients21 k u n).subtype
  refine r.codRestrict _ ?_
  intro y
  apply (mem_normalizedCobLengthAtMost21 u (n+1) (r y)).mpr
  intro w hw
  have hy : E (r y) = y.val := E.apply_symm_apply y.val
  have hw' : w ∈ (E (r y)).support := hw
  rw [hy] at hw'
  exact le_of_eq ((Finsupp.mem_supported k y.val).mp y.property hw')

private theorem normalizedCobLengthExactCoeffRealize_read21 (n : ℕ)
    (y : normalizedCobExactCoefficients21 k u n) :
    normalizedCobLengthCoefficientRead21 u n (normalizedCobLengthExactCoeffRealize21 u n y) = y := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have hy : normalizedCobCleanWordCoordinates21 k u (normalizedCobLengthExactCoeffRealize21 u n y).val =
      y.val := (normalizedCobCleanWordCoordinates21 k u).apply_symm_apply y.val
  rw [normalizedCobLengthCoefficientRead_coeff21,hy]
  by_cases hw : normalizedCobCleanLetterLength21 u w = n+1
  · exact if_pos hw
  · exact (if_neg hw).trans (((Finsupp.mem_supported' k y.val).mp y.property w hw).symm)

def normalizedCobLengthLayerFirstSeparator21 (n : ℕ) :
    normalizedCobLengthLayer21 k u n →ₗ[k] normalizedCobLengthLayer21 k u n :=
  (normalizedCobLengthLayerMk21 k u n).comp
    ((normalizedCobLengthExactCoeffRealize21 u n).comp
      ((normalizedCobFirstSeparatorExact21 u n).comp (normalizedCobLengthLayerCoeffView21 u n)))

theorem normalizedCobLengthLayerFirstSeparator_view21 (n : ℕ) (x : normalizedCobLengthLayer21 k u n) :
    normalizedCobLengthLayerCoeffView21 u n (normalizedCobLengthLayerFirstSeparator21 u n x) =
      normalizedCobFirstSeparatorExact21 u n (normalizedCobLengthLayerCoeffView21 u n x) := by
  let y := normalizedCobFirstSeparatorExact21 u n (normalizedCobLengthLayerCoeffView21 u n x)
  change normalizedCobLengthLayerCoeffView21 u n (normalizedCobLengthLayerMk21 k u n
    (normalizedCobLengthExactCoeffRealize21 u n y)) = y
  exact (normalizedCobLengthLayerCoeffView_mk21 u n (normalizedCobLengthExactCoeffRealize21 u n y)).trans
    (normalizedCobLengthExactCoeffRealize_read21 u n y)

#print axioms normalizedCobLengthLayerCoeffView_mk21
#print axioms normalizedCobLengthExactCoeffRealize_read21
#print axioms normalizedCobLengthLayerFirstSeparator_view21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
