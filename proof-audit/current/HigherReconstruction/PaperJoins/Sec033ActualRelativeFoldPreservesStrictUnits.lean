import HigherReconstruction.PaperJoins.Sec033ActualRelativeWordCollapseBarEquations
import HigherReconstruction.PaperJoins.Sec033ActualRelativeBucketQuasiFromIntegerFibre
import HigherReconstruction.HHBarUnfoldBinary

/-! Exact folded source units: the distinguished base label with residue
zero corresponds to the SAME original physical unit at exponent zero.
All higher unit-containing words remain zero after folding. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1150000

def relativeBaseRepresentative33 (d : Bool) (a : RelativeBaseLabel33 d A) : A×ℤ :=
  (relativeFrameEquiv33 d).symm (a,0)

@[simp] theorem relativeCollapse_representative33 (d : Bool) (a : RelativeBaseLabel33 d A) :
    relativeCollapseLabel33 d (relativeBaseRepresentative33 d a)=a := by
  rw [relativeCollapseLabel33,relativeBaseRepresentative33,Equiv.apply_symm_apply]

theorem relativeRepresentative_unit33 (d : Bool) (u : A) :
    relativeBaseRepresentative33 d (relativeCollapseLabel33 d (u,0))=(u,0) := by
  apply (relativeFrameEquiv33 d).injective
  rw [relativeBaseRepresentative33,Equiv.apply_symm_apply]
  cases d <;> rfl

theorem relativeRepresentative_grade33 (d : Bool) (g : A→ℤ) (a : RelativeBaseLabel33 d A) :
    wt d g (relativeBaseRepresentative33 d a)=relativeBaseGrade33 d g a := by
  have h := relativeFrame_grade33 d g (relativeBaseRepresentative33 d a)
  rw [relativeBaseRepresentative33,Equiv.apply_symm_apply,wt,mul_zero,add_zero] at h
  exact h.symm

theorem relativeFold_on_representatives33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (fb : RelativePeriodArray33 (factor d) f)
    (fg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w+p)
    (w : List (RelativeBaseLabel33 d A)) :
    relativeFoldArray33 d f w =
      relativeUnaryProjection33 d (f (w.map (relativeBaseRepresentative33 d))) := by
  have e := relativeFold_read33 d g h p f fb fg (w.map (relativeBaseRepresentative33 d))
  have he : (w.map (relativeBaseRepresentative33 d)).map (relativeCollapseLabel33 d)=w := by
    simp only [List.map_map,Function.comp_def,relativeCollapse_representative33]
    change List.map id w=w
    simp
  rw [he] at e
  exact e.symm

theorem relativeFold_unital33 (d : Bool) (g : A→ℤ) (u : A)
    (m : List (A×ℤ)→Letters k (A×ℤ))
    (mb : RelativePeriodArray33 (factor d) m)
    (mg : ∀ w b,b∈(m w).support → wt d g b=degree (wt d g) w+1)
    (hu : Unital (wt d g) (u,0) m) :
    Unital (relativeBaseGrade33 d g) (relativeCollapseLabel33 d (u,0)) (relativeFoldArray33 d m) where
  degree := by rw [←relativeRepresentative_grade33,relativeRepresentative_unit33]; exact hu.degree
  closed := by
    rw [relativeFold_on_representatives33 d g g 1 m mb mg]
    rw [List.map_cons,List.map_nil,relativeRepresentative_unit33,hu.closed,map_zero]
  left a := by
    rw [relativeFold_on_representatives33 d g g 1 m mb mg]
    rw [List.map_cons,List.map_cons,List.map_nil,relativeRepresentative_unit33,hu.left,map_neg]
    simp only [relativeUnaryProjection33,LinearMap.comp_apply,LinearEquiv.coe_coe,
      relativeFrameLinear_single33,relativeBaseRepresentative33,Equiv.apply_symm_apply,forget_single]
  right a := by
    rw [relativeFold_on_representatives33 d g g 1 m mb mg]
    rw [List.map_cons,List.map_cons,List.map_nil,relativeRepresentative_unit33,hu.right,map_smul,
      relativeRepresentative_grade33]
    simp only [relativeUnaryProjection33,LinearMap.comp_apply,LinearEquiv.coe_coe,
      relativeFrameLinear_single33,relativeBaseRepresentative33,Equiv.apply_symm_apply,forget_single]
  higher w hw hn := by
    rw [relativeFold_on_representatives33 d g g 1 m mb mg]
    have e : (u,0)∈w.map (relativeBaseRepresentative33 d) := by
      exact List.mem_map.mpr ⟨_,hw,relativeRepresentative_unit33 d u⟩
    rw [hu.higher _ e (by simpa only [List.length_map] using hn),map_zero]

theorem relativeFold_minimal33 (d : Bool) (g : A→ℤ)
    (m : List (A×ℤ)→Letters k (A×ℤ))
    (mb : RelativePeriodArray33 (factor d) m)
    (mg : ∀ w b,b∈(m w).support → wt d g b=degree (wt d g) w+1)
    (hz : ∀ a,m [a]=0) :
    ∀ a,relativeFoldArray33 d m [a]=0 := by
  intro a
  rw [relativeFold_on_representatives33 d g g 1 m mb mg,List.map_cons,List.map_nil,hz,map_zero]

theorem relativeFold_normalized33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (u : A)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (fb : RelativePeriodArray33 (factor d) f)
    (fg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w+0)
    (hu : ∀ w,(u,0)∈w → 2≤w.length → f w=0) :
    ∀ w,relativeCollapseLabel33 d (u,0)∈w → 2≤w.length → relativeFoldArray33 d f w=0 := by
  intro w hw hn
  rw [relativeFold_on_representatives33 d g h 0 f fb fg]
  have e : (u,0)∈w.map (relativeBaseRepresentative33 d) :=
    List.mem_map.mpr ⟨_,hw,relativeRepresentative_unit33 d u⟩
  rw [hu _ e (by simpa only [List.length_map] using hn),map_zero]

#print axioms relativeFold_unital33
#print axioms relativeFold_minimal33
#print axioms relativeFold_normalized33
end HigherReconstruction.Characteristic.Unfold
