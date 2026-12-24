import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldReunfoldAllGradedArrays
import HigherReconstruction.HHBarUnfoldUnary

/-! The relative parity comparison is unfolded along the fixed *even*
central period and the actual q-residue relabelling is inverted.
This does not impose q-linearity in the odd branch. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800

def relativeLiftParity33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B))
    (w : List (A×ℤ)) : Letters k (B×ℤ) :=
  (relativeFrameLinear33 d).symm
    (lift false (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) p f
      (w.map (relativeFrameEquiv33 d)))

theorem relativeLiftParity_reindex33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B)) :
    relativeReindexedArray33 d (relativeLiftParity33 d g h p f) =
      lift false (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) p f := by
  funext w
  unfold relativeReindexedArray33 relativeLiftParity33
  rw [LinearEquiv.apply_symm_apply]
  have e : (w.map (relativeFrameEquiv33 d).symm).map (relativeFrameEquiv33 d)=w := by
    simp only [List.map_map,Function.comp_def,Equiv.apply_symm_apply]
    change List.map id w=w
    simp
  rw [e]

theorem relativeLiftParity_balance33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B)) :
    RelativePeriodArray33 (factor d) (relativeLiftParity33 d g h p f) := by
  intro l r a i n
  apply (relativeFrameLinear33 d).injective
  unfold relativeLiftParity33
  rw [LinearEquiv.apply_symm_apply,relativeFrameLinear_period33,LinearEquiv.apply_symm_apply]
  simp only [List.map_append,List.map_cons]
  have hslot : relativeFrameEquiv33 d (a,i+factor d*n) =
      ((relativeFrameEquiv33 d (a,i)).1,(relativeFrameEquiv33 d (a,i)).2+n) :=
    relativeFrame_period33 d (a,i) n
  rw [hslot]
  exact even_slot (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) p f
    (l.map (relativeFrameEquiv33 d)) (r.map (relativeFrameEquiv33 d))
    ((relativeFrameEquiv33 d (a,i)).1) ((relativeFrameEquiv33 d (a,i)).2) n

theorem relativeLiftParity_grade33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B))
    (hf : Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) p f)
    (w : List (A×ℤ)) (a : B×ℤ)
    (ha : a∈(relativeLiftParity33 d g h p f w).support) :
    wt d h a=degree (wt d g) w+p := by
  change a∈(Finsupp.mapDomain (relativeFrameEquiv33 d).symm
    (lift false (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) p f
      (w.map (relativeFrameEquiv33 d)))).support at ha
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  subst a
  have he := (hf.support false _ b hb).1
  have he' := relativeFrame_grade33 d h ((relativeFrameEquiv33 d).symm b)
  rw [Equiv.apply_symm_apply] at he'
  rw [←he',he]
  congr 1
  simp only [degree,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  exact relativeFrame_grade33 d g x

theorem relativeLiftParity_fold33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B)) :
    relativeFoldArray33 d (relativeLiftParity33 d g h p f)=f := by
  funext w
  rw [relativeFoldArray33,relativeLiftParity_reindex33,forget_lift,even_sign,one_smul]
  have e : (plain w).map Prod.fst=w := by
    simp only [plain,List.map_map,Function.comp_def]
    change List.map id w=w
    simp
  rw [e]

theorem relativeLiftParity_unary33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B))
    (x : Letters k (A×ℤ)) :
    unary (relativeLiftParity33 d g h 0 f) x =
      (relativeFrameLinear33 d).symm (unary (lift false (relativeBaseGrade33 d g)
        (relativeBaseGrade33 d h) 0 f) (relativeFrameLinear33 d x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [show Finsupp.single a r=r • Finsupp.single a (1:k) by simp]
    simp only [map_smul,unary_single,relativeFrameLinear_single33]
    rfl

theorem relativeLiftParity_bij33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B))
    (hf : Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) 0 f)
    (hbij : Function.Bijective (unary f)) :
    Function.Bijective (unary (relativeLiftParity33 d g h 0 f)) := by
  have e : ⇑(unary (relativeLiftParity33 d g h 0 f)) =
      (relativeFrameLinear33 d).symm ∘
        (unary (lift false (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) 0 f)) ∘
          (relativeFrameLinear33 d) := funext (relativeLiftParity_unary33 d g h f)
  rw [e]
  exact (relativeFrameLinear33 d).symm.bijective.comp ((Parity.bij hf false hbij).comp (relativeFrameLinear33 d).bijective)

#print axioms relativeLiftParity_reindex33
#print axioms relativeLiftParity_balance33
#print axioms relativeLiftParity_grade33
#print axioms relativeLiftParity_fold33
#print axioms relativeLiftParity_bij33
end HigherReconstruction.Characteristic.Unfold
