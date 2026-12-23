import HigherReconstruction.PaperJoins.Sec025COSIndependentTypedLemma39TwoRelationQuotient
import HigherReconstruction.PaperJoins.Sec025COSExternalBlockMuPlusDeltaSameQ

/-! Independent exterior Ω calculation on real external paths followed by
faithful fixed-Hom coefficient reconstruction and honest ideal descent.
Does not import the downstream degree-slice equivalence or packed DGCategory. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap COSLift
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private abbrev outerK39 (g : A → ℤ) := fun n : ℤ => {a : A // g a=n-1}

private def externalOmegaOnPath39 (g : A → ℤ) (m : Ops k A) {i j : O} (p : ActualCobarFreePath21 H i j) :
    RawBlockAlgebra21 k (outerK39 g) := by
  let e := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma (outerK39 g)) := fun z => Finsupp.mapDomain e (m (z.map e.symm))
  let bs := p.val.map (actualCobarGenWord21 H)
  have hn : ∀ b ∈ bs, b ≠ [] := by
    intro b hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    exact t.2.property.2
  exact actualCOSOmegaOnFactors39 M (actualCOSMacroFreeFactors39 e bs hn)

/-- Independent finite coefficients: degree-one Ω on the actual sequence
of external generator blocks, first μ+Δ on each, then graded Leibniz. -/
def actualCOSDocumentedOmegaRaw39 (H : Incidence A O) (g : A → ℤ) (m : Ops k A) (i j : O) :
    (ActualCobarFreePath21 H i j →₀ k) →ₗ[k] RawBlockAlgebra21 k (outerK39 g) :=
  Finsupp.linearCombination k (externalOmegaOnPath39 g m)

private abbrev actualOuterRawReader39 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) (i j : O) :=
  (bareLinear (H:=H) k (originalCOSDegreeLabel21 g) i j).comp
    (actualCobarFreeHomLinear21 k H i j).toLinearMap

private theorem actualOuterRawReader_injective39 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) (i j : O) :
    Function.Injective (actualOuterRawReader39 k H g i j) :=
  (bareLinear_injective_at_fixed_Hom21 (H:=H) (originalCOSDegreeLabel21 g) i j).comp
    (actualCobarFreeHomLinear21 k H i j).injective

/-- 130 gave the pure-macro reading. Extend it to ALL actual finite
external linear combinations before modding out either relation ideal. -/
theorem actualCOSDocumentedOmegaRaw_all39 (W : Objectwise H g u m) (i j : O) :
    actualCOSDocumentedOmegaRaw39 H g m i j =
      (bareLinear (H:=H) k (originalCOSDegreeLabel21 g) i j).comp
        ((originalCobarLiftD21 W i j).comp (actualCobarFreeHomLinear21 k H i j).toLinearMap) := by
  let e := originalCOSDegreeLabel21 g
  let T := actualCobarFreeHomLinear21 k H i j
  let E := actualCobarFreeMacroEquiv21 H i j
  let M : Ops k (Sigma (outerK39 g)) := fun z => Finsupp.mapDomain e (m (z.map e.symm))
  apply Finsupp.lhom_ext
  intro p c
  have sc : Finsupp.single p c = c • Finsupp.single p (1:k) := by simp
  rw [sc,map_smul,map_smul]
  apply congrArg (fun y : RawBlockAlgebra21 k (outerK39 g) => c • y)
  have atPath : T (Finsupp.single p 1) = Finsupp.single (E p) 1 :=
    Finsupp.mapDomain_single
  change Finsupp.linearCombination k (externalOmegaOnPath39 g m) (Finsupp.single p 1) =
    bareLinear k e i j (originalCobarLiftD21 W i j (T (Finsupp.single p 1)))
  rw [Finsupp.linearCombination_single,one_smul,atPath,(originalCobarQuotD_certificate21 W i j).1]
  have sb : bareLinear k e i j (Finsupp.single (E p) 1)=bareRead k e (E p) := by
    change (Finsupp.linearCombination k _) (Finsupp.single (E p) 1) = _
    rw [Finsupp.linearCombination_single,one_smul]
  rw [sb]
  exact actualCOSOmegaDifferential_onOriginalMacro39 e M (E p)

private theorem actualOmegaInRange39 (W : Objectwise H g u m) (i j : O)
    (x : ActualCobarFreePath21 H i j →₀ k) :
    actualCOSDocumentedOmegaRaw39 H g m i j x ∈ LinearMap.range (actualOuterRawReader39 k H g i j) := by
  let T := actualCobarFreeHomLinear21 k H i j
  let B := bareLinear (H:=H) k (originalCOSDegreeLabel21 g) i j
  refine ⟨T.symm (originalCobarLiftD21 W i j (T x)),?_⟩
  change B (T (T.symm _))=_
  rw [T.apply_symm_apply]
  exact (LinearMap.congr_fun (actualCOSDocumentedOmegaRaw_all39 W i j) x).symm

/-- Definition by the independent raw COS formula and the coefficient
chart's genuine range equivalence. No occurrence of q or its inverse in
the action on data; the range-membership witness is proof-irrelevant. -/
def actualCOSDocumentedOmegaFree39 (W : Objectwise H g u m) (i j : O) :
    (ActualCobarFreePath21 H i j →₀ k) →ₗ[k] (ActualCobarFreePath21 H i j →₀ k) :=
  let R := actualOuterRawReader39 k H g i j
  let E := LinearEquiv.ofInjective R (actualOuterRawReader_injective39 k H g i j)
  E.symm.toLinearMap.comp ((actualCOSDocumentedOmegaRaw39 H g m i j).codRestrict (LinearMap.range R)
    (actualOmegaInRange39 W i j))

theorem actualCOSDocumentedOmegaFree_reads39 (W : Objectwise H g u m) (i j : O)
    (x : ActualCobarFreePath21 H i j →₀ k) :
    actualOuterRawReader39 k H g i j (actualCOSDocumentedOmegaFree39 W i j x) =
      actualCOSDocumentedOmegaRaw39 H g m i j x := by
  let R := actualOuterRawReader39 k H g i j
  let E := LinearEquiv.ofInjective R (actualOuterRawReader_injective39 k H g i j)
  let y : (LinearMap.range R) := ⟨actualCOSDocumentedOmegaRaw39 H g m i j x,actualOmegaInRange39 W i j x⟩
  exact congrArg Subtype.val (E.apply_symm_apply y)

/-- The unique representative with the documented raw value projects to
the same named q. In particular this does NOT say quotient representatives
themselves are unique. -/
theorem actualCOSDocumentedOmega_onRepresentative39 (W : Objectwise H g u m) (i j : O)
    (x y : ActualCobarFreePath21 H i j →₀ k)
    (read : actualOuterRawReader39 k H g i j y = actualCOSDocumentedOmegaRaw39 H g m i j x) :
    actualCOSIndependentUQuotientEquiv39 W i j ((actualCOSRelationSpan39 W i j).mkQ y) =
      originalCobarQuotD21 W i j
        (actualCOSIndependentUQuotientEquiv39 W i j ((actualCOSRelationSpan39 W i j).mkQ x)) := by
  let T := actualCobarFreeHomLinear21 k H i j
  let K := unitSpan W i j
  have hr := LinearMap.congr_fun (actualCOSDocumentedOmegaRaw_all39 W i j) x
  have hT : T y=originalCobarLiftD21 W i j (T x) :=
    (bareLinear_injective_at_fixed_Hom21 (H:=H) (originalCOSDegreeLabel21 g) i j) (read.trans hr)
  exact (congrArg K.mkQ hT).trans ((originalCobarQuotD_certificate21 W i j).2.1 (T x)).symm

private theorem documentedOmega_preservesRelation39 (W : Objectwise H g u m) (i j : O) :
    actualCOSRelationSpan39 W i j ≤
      (actualCOSRelationSpan39 W i j).comap (actualCOSDocumentedOmegaFree39 W i j) := by
  intro x hx
  let J := actualCOSRelationSpan39 W i j
  let E := actualCOSIndependentUQuotientEquiv39 W i j
  let d := actualCOSDocumentedOmegaFree39 W i j
  have zero : J.mkQ x=0 := (Submodule.Quotient.mk_eq_zero J).mpr hx
  change d x ∈ J
  apply (Submodule.Quotient.mk_eq_zero J).mp
  apply E.injective
  have e := actualCOSDocumentedOmega_onRepresentative39 W i j x (d x)
    (actualCOSDocumentedOmegaFree_reads39 W i j x)
  change E (J.mkQ (d x))=originalCobarQuotD21 W i j (E (J.mkQ x)) at e
  simpa only [zero,map_zero] using e

def actualCOSDocumentedOmegaQuot39 (W : Objectwise H g u m) (i j : O) :
    let J := actualCOSRelationSpan39 W i j
    ((ActualCobarFreePath21 H i j →₀ k) ⧸ J) →ₗ[k] ((ActualCobarFreePath21 H i j →₀ k) ⧸ J) :=
  let J := actualCOSRelationSpan39 W i j
  J.mapQ J (actualCOSDocumentedOmegaFree39 W i j) (documentedOmega_preservesRelation39 W i j)

theorem actualCOSDocumentedOmegaQuot_sameQ39 (W : Objectwise H g u m) (i j : O)
    (x : (ActualCobarFreePath21 H i j →₀ k) ⧸ actualCOSRelationSpan39 W i j) :
    actualCOSIndependentUQuotientEquiv39 W i j (actualCOSDocumentedOmegaQuot39 W i j x) =
      originalCobarQuotD21 W i j (actualCOSIndependentUQuotientEquiv39 W i j x) := by
  obtain ⟨z,rfl⟩ := (actualCOSRelationSpan39 W i j).mkQ_surjective x
  exact actualCOSDocumentedOmega_onRepresentative39 W i j z _
    (actualCOSDocumentedOmegaFree_reads39 W i j z)

#print axioms actualCOSDocumentedOmegaRaw_all39
#print axioms actualCOSDocumentedOmegaFree_reads39
#print axioms actualCOSDocumentedOmega_onRepresentative39
#print axioms actualCOSDocumentedOmegaQuot_sameQ39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end