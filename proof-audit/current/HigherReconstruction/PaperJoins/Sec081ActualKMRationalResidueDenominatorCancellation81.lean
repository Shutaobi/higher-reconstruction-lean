import HigherReconstruction.PaperJoins.Sec081ActualKMRelativeResidueArithmetic
import HigherReconstruction.PaperJoins.Sec081NativeResidueGeneratorsFromCommonDenseReads81
import D5ActualPublishedCentralSameOriginalAtlas
import D5ActualPrincipalCutDenominator
import D5ActualAtlasChartPrincipalBasis
import D5GeoKMUniversalFirstActualOldBNonzero
import D5GeoKMUniversalSixthActualOldANonzero

/-! The scalar numerator and denominator in the actual original six
Poincare-residue charts. On the five V pivots take the oriented local
generator dp∧dq (with the sign of dX∧dY∧dZ fixed by the residue convention);
on the U chart take dv∧dZ/H with its same induced orientation. The
standard transformation formula of rational Poincare residues is read
on precisely the common intersections where the literal denominators
are inverted. Neither full pair compatibility nor an O-line
trivialization is an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

variable (K : Type u) [Field K] [CharZero K]
local instance kmRationalPivotRing81 (r : Fin 5) : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)

def nativeOriginalKMResidueDen81 : (a : Option (Fin 5)) → originalSixChartRing K a
  | none => oldUPrincipalRead K (oldUA K)
  | some r => oldToResidual K r (originalOldVB K) * oldXAt K r

/-- Values of the partial derivatives that occur in the actual coordinate
changes may be read in the chart ring. The identities hold for every such
value. In V they are P_z,S_z,G_u,G_z,L_u and in U they are P_z,S_z. -/
def nativeOriginalKMResidueNum81 :
    (a : Option (Fin 5)) → (Fin 5 → originalSixChartRing K a) → originalSixChartRing K a
  | none, δ =>
      Matrix.det !![1, 0, δ 0;
        oldUPrincipalRead K (oldUCoeff K (oldUV K)), oldUPrincipalRead K (oldUA K), δ 1;
        0, 0, 1]
  | some r, δ =>
      let d : Fin 5 → EAt K r := fun i => δ i
      let B : EAt K r := oldToResidual K r (originalOldVB K)
      let U : EAt K r := oldToResidual K r (originalOldVU K)
      Matrix.det !![B, U, d 0; 0, 1, d 1; 0, 0, 1] *
      Matrix.det !![1, 0, 0; 2 * d 2, 1, 2 * d 3; 2 * U, 0, 1] *
      Matrix.det !![-(2 * (eAtCoeff K r (prefixAt K r) + pAt K r * qAt K r * d 4)),
        -(2 * pAt K r * pAt K r * d 4); qAt K r, pAt K r]

omit [CharZero K] in
theorem nativeOriginalKMResidueNum_eq_den81 (a : Option (Fin 5))
    (δ : Fin 5 → originalSixChartRing K a) :
    nativeOriginalKMResidueNum81 K a δ = nativeOriginalKMResidueDen81 K a := by
  cases a with
  | none =>
      exact actualKMFirstUResidueJacobian81 _ _ _ _
  | some r =>
      let d : Fin 5 → EAt K r := fun i => δ i
      let B : EAt K r := oldToResidual K r (originalOldVB K)
      let U : EAt K r := oldToResidual K r (originalOldVU K)
      change Matrix.det !![B, U, d 0; 0, 1, d 1; 0, 0, 1] *
        Matrix.det !![1, 0, 0; 2 * d 2, 1, 2 * d 3; 2 * U, 0, 1] *
        Matrix.det !![-(2 * (eAtCoeff K r (prefixAt K r) + pAt K r * qAt K r * d 4)),
          -(2 * pAt K r * pAt K r * d 4); qAt K r, pAt K r] = B * oldXAt K r
      rw [actualKMFirstVResidueJacobian81, actualKMFirstVNormalizedResidueJacobian81,
        actualKMResidualPivotResidueJacobian81, mul_one]

/-- The exact nonzero denominators are on the original universal
charts, before Cartan specialization. This permits the dense-domain
restriction of a torsion-free relative differential line. -/
theorem nativeOriginalKMResidueDen_ne_zero81 (a : Option (Fin 5)) :
    nativeOriginalKMResidueDen81 K a ≠ 0 := by
  cases a with
  | none => exact oldUPrincipal_A_ne_zero K
  | some r =>
      let e := universal_residual_eliminate_U K r
      have hv : e (eAtCoeff K r (vProduct K)) ≠ 0 := by
        intro h
        exact universal_residual_vProduct_ne_zero K r
          (e.injective (h.trans (map_zero e).symm))
      have hB : e (oldToResidual K r (originalOldVB K)) ≠ 0 := by
        intro h
        exact originalPivot_B_ne_zero K r (e.injective (h.trans (map_zero e).symm))
      have hX : e (oldXAt K r) ≠ 0 := by
        intro h
        have q := congrArg e (pivot_old_ambient_relation K r)
        simp only [map_add, map_mul, map_ofNat, map_zero, h, zero_mul, zero_add] at q
        exact (mul_ne_zero (by norm_num : (2 : EFree K) ≠ 0) hv) q
      intro h
      change oldToResidual K r (originalOldVB K) * oldXAt K r = 0 at h
      have q := congrArg e h
      simp only [map_mul, map_zero] at q
      exact mul_ne_zero hB hX q

/-- Literal map from an original coordinate ring to sections on a
subopen of its actual image. No ring hom or new geometry is selected
by the rational residue read. -/
def nativeOriginalKMResidueChartRead81 (a : Fin 6)
    (V : (independentOldRawScheme K).Opens)
    (h : V ≤ nativeD5IndependentOldOrderedAtlas K a) :
    originalSixChartRing K (nativeD5SixChartIndex a) →+*
      (independentOldRawScheme K).presheaf.obj (op V) := by
  let j := independentOldWireSixIncl K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion j := independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  exact (nativeActualOpenRingRestriction j.opensRange V h).comp
    (nativeActualChartRingIso j).inv.hom

def nativeOriginalKMResidueDenOpen81 (a : Fin 6) : (independentOldRawScheme K).Opens := by
  let j := independentOldWireSixIncl K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion j := independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  exact nativeActualChartBasicOpen j (nativeOriginalKMResidueDen81 K (nativeD5SixChartIndex a))

theorem nativeOriginalKMResidueDenOpen_le81 (a : Fin 6) :
    nativeOriginalKMResidueDenOpen81 K a ≤ nativeD5IndependentOldOrderedAtlas K a := by
  let j := independentOldWireSixIncl K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion j := independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  exact nativeActualChartBasicOpen_le j _

/-- Inverting the actual old denominator makes its *literal* scalar
read a unit on every smaller open, by the canonical principal-ring read. -/
theorem nativeOriginalKMResidueChartRead_unit81 (a : Fin 6)
    (W : (independentOldRawScheme K).Opens) (hW : W ≤ nativeOriginalKMResidueDenOpen81 K a) :
    IsUnit (nativeOriginalKMResidueChartRead81 K a W (hW.trans (nativeOriginalKMResidueDenOpen_le81 K a))
      (nativeOriginalKMResidueDen81 K (nativeD5SixChartIndex a))) := by
  let j := independentOldWireSixIncl K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion j := independentOldWireSixIncl_open K (nativeD5SixChartIndex a)
  let d := nativeOriginalKMResidueDen81 K (nativeD5SixChartIndex a)
  let V := nativeOriginalKMResidueDenOpen81 K a
  have hv : V ≤ j.opensRange := nativeOriginalKMResidueDenOpen_le81 K a
  have hp : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen d := nativeActualChartBasicOpen_preimage j d
  let q := nativeActualPrincipalOpenRingIso j V d hv hp
  have hUnit : IsUnit (nativeActualOpenRingRestriction j.opensRange V hv
      ((nativeActualChartRingIso j).inv d)) := by
    rw [nativeActualPrincipalCutDenominator_reads j V d d hv hp]
    exact IsUnit.map q.inv.hom (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away d) d)
  change IsUnit (nativeActualOpenRingRestriction j.opensRange W (hW.trans hv)
    ((nativeActualChartRingIso j).inv d))
  rw [nativeActualOpenRingRestriction_comp_apply j.opensRange V W hv hW
    ((nativeActualChartRingIso j).inv d)]
  exact IsUnit.map (nativeActualOpenRingRestriction V W hW) hUnit

def nativeOriginalKMResidueCommon81 (a b : Fin 6) : (independentOldRawScheme K).Opens :=
  nativeOriginalKMResidueDenOpen81 K a ⊓ nativeOriginalKMResidueDenOpen81 K b

theorem nativeOriginalKMResidueCommon_le81 (a b : Fin 6) :
    nativeOriginalKMResidueCommon81 K a b ≤ nativeD5IndependentOldOrderedAtlas K a ⊓
      nativeD5IndependentOldOrderedAtlas K b :=
  le_inf (inf_le_left.trans (nativeOriginalKMResidueDenOpen_le81 K a))
    (inf_le_right.trans (nativeOriginalKMResidueDenOpen_le81 K b))

private theorem kmResidueUnitCancel81 {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (d : R) (x y : M) (hu : IsUnit d) (h : d • x = d • y) : x = y := by
  obtain ⟨e, rfl⟩ := hu
  have hm : (↑(e⁻¹) : R) * (↑e : R) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using
      congrArg (fun v : Rˣ => (v : R)) (inv_mul_cancel e)
  have q := congrArg (fun z : M => (↑(e⁻¹) : R) • z) h
  simpa only [← mul_smul, hm, one_smul] using q

/-- The named general rational Poincare-residue transformation
is applied to the same native line, with these fixed actual
coordinate changes, and the same rational section on each named
common domain. Denominator cancellation is not a supplied field.
The standard torsion-free restriction on this dense domain is the
only extension-from-dense input. -/
structure NativeOriginalKMRationalResidueRead81 where
  L : (independentOldRawScheme K).Modules
  gen : ∀ a : Fin 6, chartSections (nativeD5IndependentOldOrderedAtlas K a) L
  basis : ∀ a (V : (independentOldRawScheme K).Opens)
      (h : V ≤ nativeD5IndependentOldOrderedAtlas K a),
    Function.Bijective (fun r : chartRing V => r • nativeActualSectionsRestriction
      (nativeD5IndependentOldOrderedAtlas K a) V h L (gen a))
  derivative : ∀ a : Fin 6, Fin 5 → originalSixChartRing K (nativeD5SixChartIndex a)
  residue : ∀ a b : Fin 6, chartSections (nativeOriginalKMResidueCommon81 K a b) L
  injective : ∀ a b, Function.Injective (nativeActualSectionsRestriction
    (nativeD5IndependentOldOrderedAtlas K a ⊓ nativeD5IndependentOldOrderedAtlas K b)
    (nativeOriginalKMResidueCommon81 K a b) (nativeOriginalKMResidueCommon_le81 K a b) L)
  leftFormula : ∀ a b : Fin 6,
    let D := nativeOriginalKMResidueCommon81 K a b
    let h := (nativeOriginalKMResidueCommon_le81 K a b).trans inf_le_left
    let φ := nativeOriginalKMResidueChartRead81 K a D h
    φ (nativeOriginalKMResidueDen81 K (nativeD5SixChartIndex a)) • residue a b =
    φ (nativeOriginalKMResidueNum81 K (nativeD5SixChartIndex a) (derivative a)) •
      nativeActualSectionsRestriction (nativeD5IndependentOldOrderedAtlas K a) D h L (gen a)
  rightFormula : ∀ a b : Fin 6,
    let D := nativeOriginalKMResidueCommon81 K a b
    let h := (nativeOriginalKMResidueCommon_le81 K a b).trans inf_le_right
    let φ := nativeOriginalKMResidueChartRead81 K b D h
    φ (nativeOriginalKMResidueDen81 K (nativeD5SixChartIndex b)) • residue a b =
    φ (nativeOriginalKMResidueNum81 K (nativeD5SixChartIndex b) (derivative b)) •
      nativeActualSectionsRestriction (nativeD5IndependentOldOrderedAtlas K b) D h L (gen b)

/-- Actual internal common-domain equality, obtained from the general
transformation formula by the four strict determinant computations
and genuine principal-localization unit maps. -/
theorem NativeOriginalKMRationalResidueRead81.sameResidue
    (O : NativeOriginalKMRationalResidueRead81 K) (a b : Fin 6) :
    nativeActualSectionsRestriction (nativeD5IndependentOldOrderedAtlas K a)
      (nativeOriginalKMResidueCommon81 K a b)
      ((nativeOriginalKMResidueCommon_le81 K a b).trans inf_le_left) O.L (O.gen a) =
    nativeActualSectionsRestriction (nativeD5IndependentOldOrderedAtlas K b)
      (nativeOriginalKMResidueCommon81 K a b)
      ((nativeOriginalKMResidueCommon_le81 K a b).trans inf_le_right) O.L (O.gen b) := by
  let D := nativeOriginalKMResidueCommon81 K a b
  let ha := (nativeOriginalKMResidueCommon_le81 K a b).trans inf_le_left
  let hb := (nativeOriginalKMResidueCommon_le81 K a b).trans inf_le_right
  let α := nativeOriginalKMResidueChartRead81 K a D ha
  let β := nativeOriginalKMResidueChartRead81 K b D hb
  let sa := nativeActualSectionsRestriction (nativeD5IndependentOldOrderedAtlas K a) D ha O.L (O.gen a)
  let sb := nativeActualSectionsRestriction (nativeD5IndependentOldOrderedAtlas K b) D hb O.L (O.gen b)
  let da := α (nativeOriginalKMResidueDen81 K (nativeD5SixChartIndex a))
  let db := β (nativeOriginalKMResidueDen81 K (nativeD5SixChartIndex b))
  have hda : IsUnit da := nativeOriginalKMResidueChartRead_unit81 K a D inf_le_left
  have hdb : IsUnit db := nativeOriginalKMResidueChartRead_unit81 K b D inf_le_right
  have hA : da • sa = da • O.residue a b := by
    have h := O.leftFormula a b
    dsimp only at h
    rw [nativeOriginalKMResidueNum_eq_den81] at h
    exact h.symm
  have hB : db • sb = db • O.residue a b := by
    have h := O.rightFormula a b
    dsimp only at h
    rw [nativeOriginalKMResidueNum_eq_den81] at h
    exact h.symm
  exact (kmResidueUnitCancel81 da sa _ hda hA).trans
    (kmResidueUnitCancel81 db sb _ hdb hB).symm

def NativeOriginalKMRationalResidueRead81.compatible (O : NativeOriginalKMRationalResidueRead81 K) :
    NativeActualCompatibleLineGenerators81 O.L (nativeD5IndependentOldOrderedAtlas K) :=
  nativeActualCompatibleLineGeneratorsOfCommonReads81 O.L (nativeD5IndependentOldOrderedAtlas K)
    O.gen O.basis (nativeOriginalKMResidueCommon81 K) (nativeOriginalKMResidueCommon_le81 K)
    O.injective (O.sameResidue K)

#print axioms nativeOriginalKMResidueNum_eq_den81
#print axioms nativeOriginalKMResidueDen_ne_zero81
#print axioms nativeOriginalKMResidueChartRead_unit81
#print axioms NativeOriginalKMRationalResidueRead81.sameResidue
#print axioms NativeOriginalKMRationalResidueRead81.compatible
end HigherReconstruction.D5ActualAffine
end
