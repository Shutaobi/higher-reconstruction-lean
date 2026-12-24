import HigherReconstruction.PaperJoins.Sec033ActualRelativeUnfoldParityBackToOriginalArrays
import HigherReconstruction.PaperJoins.Sec033ActualRelativeCollapseCorestrictAndTaylor
import HigherReconstruction.HHBarRouteExtract

/-! Lift a genuine folded parity comparison back to the full original
relative bar route. The full chain identity is detected at homogeneous
cogenerators using relative residue projection, not by falsely assuming
the projection injective on arbitrary tensor words. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800

private theorem relativeCore_eq33 (d : Bool) (g : A→ℤ) (n : ℤ)
    {x y : Words k (A×ℤ)} (hx : x∈Homogeneous k (wt d g) n)
    (hy : y∈Homogeneous k (wt d g) n)
    (e : relativeWordCollapse33 d x=relativeWordCollapse33 d y) :
    corestrict x=corestrict y := by
  have E := congrArg corestrict e
  rw [relativeCollapse_corestrict33,relativeCollapse_corestrict33] at E
  have E' : relativeBucketEquiv33 d g n ⟨corestrict x,fiber_iff.mpr (grade_core hx)⟩ =
      relativeBucketEquiv33 d g n ⟨corestrict y,fiber_iff.mpr (grade_core hy)⟩ :=
    Subtype.ext E
  exact congrArg Subtype.val ((relativeBucketEquiv33 d g n).injective E')

private theorem relativeExpand_grade33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (hf : Graded (wt d g) (wt d h) f) {i : ℤ}
    {x : Words k (A×ℤ)} (hx : x∈Homogeneous k (wt d g) i) :
    expand f x∈Homogeneous k (wt d h) i := by
  apply map_mem_of_single
  intro w hw
  have e : degree (wt d g) (FreeMonoid.toList w)=i := (Finsupp.mem_supported k _).mp hx hw
  rw [←e]
  exact expand_word_grade _ _ _ hf (FreeMonoid.toList w)

theorem relativeLiftParity_chain33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (m : List (A×ℤ)→Letters k (A×ℤ)) (r : List (B×ℤ)→Letters k (B×ℤ))
    (mb : RelativePeriodArray33 (factor d) m) (rb : RelativePeriodArray33 (factor d) r)
    (mg : ∀ w a,a∈(m w).support → wt d g a=degree (wt d g) w+1)
    (rg : ∀ w a,a∈(r w).support → wt d h a=degree (wt d h) w+1)
    (mform : Form (wt d g) 1 (insertionBar (wt d g) m))
    (rform : Form (wt d h) 1 (insertionBar (wt d h) r))
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B))
    (hf : Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) 0 f)
    (comm : (expand f).comp (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m)) =
      (insertionBar (relativeBaseGrade33 d h) (relativeFoldArray33 d r)).comp (expand f)) :
    let F := relativeLiftParity33 d g h 0 f
    (expand F).comp (insertionBar (wt d g) m) =
      (insertionBar (wt d h) r).comp (expand F) := by
  let F := relativeLiftParity33 d g h 0 f
  have fg : Graded (wt d g) (wt d h) F := by
    intro w _ a ha
    simpa only [add_zero] using relativeLiftParity_grade33 d g h 0 f hf w a ha
  have fg' (w) (a) (ha : a∈(F w).support) : wt d h a=degree (wt d g) w := by
    simpa only [add_zero] using relativeLiftParity_grade33 d g h 0 f hf w a ha
  have fb : RelativePeriodArray33 (factor d) F := relativeLiftParity_balance33 d g h 0 f
  have FF : relativeFoldArray33 d F=f := relativeLiftParity_fold33 d g h 0 f
  change (expand F).comp (insertionBar (wt d g) m) =
    (insertionBar (wt d h) r).comp (expand F)
  symm
  apply (corestrict_defect_iff F _ _ fg (insertion_odd _ _) (insertion_odd _ _)).mp
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,defect,LinearMap.sub_apply,map_sub,LinearMap.zero_apply,
    sub_eq_zero,LinearMap.comp_apply,LinearMap.comp_apply]
  apply relativeCore_eq33 d h _ (rform.grade (relativeExpand_grade33 d g h F fg (word_grade _ w)))
    (relativeExpand_grade33 d g h F fg (mform.1 w))
  rw [relativeCollapse_insert33 d h r rb rg,
    relativeCollapse_expand33 d g h F fb fg',
    relativeCollapse_expand33 d g h F fb fg',
    relativeCollapse_insert33 d g m mb mg,FF]
  exact (LinearMap.congr_fun comm _).symm

private theorem residue_unit_degree33 (d : Bool) (g : A→ℤ) (u : A)
    (hu : g u = -1) : relativeBaseGrade33 d g (relativeCollapseLabel33 d (u,0)) = -1 := by
  have e := relativeFrame_grade33 d g (u,0)
  have e' : (relativeFrameEquiv33 d (u,0)).2=0 := by cases d <;> rfl
  change relativeBaseGrade33 d g (relativeCollapseLabel33 d (u,0))+
    2*(relativeFrameEquiv33 d (u,0)).2 = g u+step d*0 at e
  rw [e',mul_zero,mul_zero,add_zero,add_zero,hu] at e
  exact e

/-- Strict unitality survives true relative unfolding. The base unit
retains its original residue label 0 and its physical exponent 0. -/
theorem relativeLiftParity_strict33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (u : A) (v : B) (gu : g u= -1) (gv : h v= -1)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B))
    (s : HHBarMap.Strict (relativeCollapseLabel33 d (u,0)) (relativeCollapseLabel33 d (v,0)) f) :
    HHBarMap.Strict (u,0) (v,0) (relativeLiftParity33 d g h 0 f) where
  unit := by
    apply (relativeFrameLinear33 d).injective
    rw [relativeLiftParity33,LinearEquiv.apply_symm_apply,relativeFrameLinear_single33]
    simp only [List.map_cons,List.map_nil,lift,cross_one,sign_zero,one_smul,degree,List.sum_cons,
      List.sum_nil,add_zero]
    change move false (relativeBaseGrade33 d h) (wt false (relativeBaseGrade33 d g)
      (relativeFrameEquiv33 d (u,0))) (f [relativeCollapseLabel33 d (u,0)]) =
        Finsupp.single (relativeFrameEquiv33 d (v,0)) 1
    rw [s.unit,move_single,relativeFrame_grade33]
    have e : (relativeFrameEquiv33 d (v,0)).2=0 := by cases d <;> rfl
    have e' : wt d g (u,0)=-1 := by simp [wt,gu]
    rw [e',residue_unit_degree33 d h v gv]
    apply congrArg (fun a=>Finsupp.single a (1:k))
    apply Prod.ext
    · rfl
    · rw [e]
      rfl
  higher := by
    intro w hu hw
    unfold relativeLiftParity33 lift
    have hu' : relativeCollapseLabel33 d (u,0)∈w.map (relativeCollapseLabel33 d) :=
      List.mem_map.mpr ⟨(u,0),hu,rfl⟩
    have hlen : 2≤(w.map (relativeCollapseLabel33 d)).length := by
      rw [List.length_map]; exact hw
    have he : (w.map (relativeFrameEquiv33 d)).map Prod.fst=w.map (relativeCollapseLabel33 d) := by
      rw [List.map_map]
      rfl
    rw [he,s.higher _ hu' hlen,map_zero,smul_zero,map_zero]

#print axioms relativeLiftParity_chain33
#print axioms relativeLiftParity_strict33
end HigherReconstruction.Characteristic.Unfold
