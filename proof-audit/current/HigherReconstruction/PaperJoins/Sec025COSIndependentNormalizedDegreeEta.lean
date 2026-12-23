import HigherReconstruction.PaperJoins.Sec025COSIndependentTypedLemma39TwoRelationQuotient
import HigherReconstruction.PaperJoins.Sec025COSOriginalDifferentialIntegerAll
/- After the independently generated two-relation quotient, import the
formal Sec025COSOriginalDifferentialIntegerAll if not already in scope. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- Ordinary grading of Ω: desuspend *each* positive B∞ generator once. -/
def actualCOSOuterIntegerSlice39 (k : Type) [Field k] (H : Incidence A O)
    (g : A → ℤ) (i j : O) (n : ℤ) : Submodule k (ActualCobarFreePath21 H i j →₀ k) :=
  Finsupp.supported k k {P | degree (fun b => degree g (actualCobarGenWord21 H b)+1) P.val=n}

theorem actualCOSOuterIntegerSlice_read39 (H : Incidence A O) (g : A → ℤ) (i j : O) (n : ℤ) :
    (actualCOSOuterIntegerSlice39 k H g i j n).map (actualCobarFreeHomLinear21 k H i j).toLinearMap =
      originalSourceIntSlice21 (H:=H) k g i j n := by
  let f := actualCobarFreeMacroEquiv21 H i j
  let S : Set (ActualCobarFreePath21 H i j) :=
    {P | degree (fun b => degree g (actualCobarGenWord21 H b)+1) P.val=n}
  let T : Set (Macro H i j) := {P | degree (fun b : List A => degree g b+1) P.val=n}
  change (Finsupp.supported k k S).map (Finsupp.lmapDomain k k f) = Finsupp.supported k k T
  rw [Finsupp.lmapDomain_supported]
  apply congrArg (Finsupp.supported k k)
  ext P
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (actualCobarFreeMacro_degree21 H g x).trans hx
  · intro hP
    refine ⟨f.symm P,?_,f.apply_symm_apply P⟩
    have d := actualCobarFreeMacro_degree21 H g (f.symm P)
    change degree (fun b : List A => degree g b+1) (f (f.symm P)).val = _ at d
    rw [f.apply_symm_apply] at d
    exact d.symm.trans hP

/-- The same independent quotient isomorphism maps *each genuine integer
piece onto*, not just preserving homogeneous pure basis words. -/
theorem actualCOSOuterQuotInteger_read39 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    (((actualCOSOuterIntegerSlice39 k H g i j n).map (actualCOSRelationSpan39 W i j).mkQ).map
      (actualCOSIndependentUQuotientEquiv39 W i j).toLinearMap) =
      (originalSourceIntSlice21 (H:=H) k g i j n).map (unitSpan W i j).mkQ := by
  let T := actualCobarFreeHomLinear21 k H i j
  have hT := actualCOSOuterIntegerSlice_read39 (k:=k) H g i j n
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨T x,?_,rfl⟩
    rw [← hT]
    exact ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    rw [← hT] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨(actualCOSRelationSpan39 W i j).mkQ x,⟨x,hx,rfl⟩,rfl⟩

/-- The native-to-exterior direction required by the all-cut cofree ρ
construction, with *no choice* of a degreewise coordinate equivalence. -/
def actualCOSNativeToDocumentedUSlice39 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    ((originalSourceIntSlice21 (H:=H) k g i j n).map (unitSpan W i j).mkQ : Type) ≃ₗ[k]
      ((actualCOSOuterIntegerSlice39 k H g i j n).map (actualCOSRelationSpan39 W i j).mkQ : Type) :=
  ((actualCOSIndependentUQuotientEquiv39 W i j).ofSubmodules _ _
    (actualCOSOuterQuotInteger_read39 W i j n)).symm

#print axioms actualCOSOuterIntegerSlice_read39
#print axioms actualCOSOuterQuotInteger_read39
#print axioms actualCOSNativeToDocumentedUSlice39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end