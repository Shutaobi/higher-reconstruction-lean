import HigherReconstruction.PaperJoins.Sec033ActualRelativeWordCollapseBarEquations

/-! The original integer A-infinity identities descend to the actual
q-residue parity fold. The word projection maps the original bar
operations and is surjective. No parity identity is an input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1050000

theorem relativeFold_square33 (d : Bool) (g : A→ℤ)
    (m : List (A×ℤ)→Letters k (A×ℤ))
    (hb : RelativePeriodArray33 (factor d) m)
    (hg : ∀ w a,a∈(m w).support → wt d g a=degree (wt d g) w+1)
    (sq : (insertionBar (wt d g) m).comp (insertionBar (wt d g) m)=0) :
    (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m)).comp
      (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m))=0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := relativeWordCollapse_surjective33 (k:=k) (A:=A) d y
  rw [LinearMap.comp_apply,←relativeCollapse_insert33 d g m hb hg,
    ←relativeCollapse_insert33 d g m hb hg]
  have h := LinearMap.congr_fun sq x
  rw [LinearMap.comp_apply,LinearMap.zero_apply] at h
  rw [h,map_zero,LinearMap.zero_apply]

theorem relativeFold_chain33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (m : List (A×ℤ)→Letters k (A×ℤ))
    (r : List (B×ℤ)→Letters k (B×ℤ))
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (mb : RelativePeriodArray33 (factor d) m)
    (rb : RelativePeriodArray33 (factor d) r)
    (fb : RelativePeriodArray33 (factor d) f)
    (mg : ∀ w a,a∈(m w).support → wt d g a=degree (wt d g) w+1)
    (rg : ∀ w a,a∈(r w).support → wt d h a=degree (wt d h) w+1)
    (fg : ∀ w a,a∈(f w).support → wt d h a=degree (wt d g) w)
    (comm : (expand f).comp (insertionBar (wt d g) m) =
      (insertionBar (wt d h) r).comp (expand f)) :
    (expand (relativeFoldArray33 d f)).comp
      (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m)) =
      (insertionBar (relativeBaseGrade33 d h) (relativeFoldArray33 d r)).comp
        (expand (relativeFoldArray33 d f)) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := relativeWordCollapse_surjective33 (k:=k) (A:=A) d y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,←relativeCollapse_insert33 d g m mb mg,
    ←relativeCollapse_expand33 d g h f fb fg,←relativeCollapse_expand33 d g h f fb fg,
    ←relativeCollapse_insert33 d h r rb rg]
  exact congrArg (relativeWordCollapse33 d) (LinearMap.congr_fun comm x)

#print axioms relativeFold_square33
#print axioms relativeFold_chain33
end HigherReconstruction.Characteristic.Unfold
