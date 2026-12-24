import HigherReconstruction.PaperJoins.Sec033ActualRelativeWordCollapseBarEquations
import HigherReconstruction.PaperJoins.Sec033ActualRelativeBucketQuasiFromIntegerFibre

/-! The literal relative residue projection commutes with the actual
corestriction and finite Taylor reads, as well as the full bar operator.
This permits comparing actual native suspended multiplication in the
parity fold without changing any coefficients. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 900000

theorem relativeCollapse_corestrict33 (d : Bool) (x : Words k (A×ℤ)) :
    corestrict (relativeWordCollapse33 d x) = relativeUnaryProjection33 d (corestrict x) := by
  have H : (corestrict : Words k (RelativeBaseLabel33 d A) →ₗ[k] Letters k (RelativeBaseLabel33 d A)).comp (relativeWordCollapse33 d) =
      (relativeUnaryProjection33 d).comp (corestrict : Words k (A×ℤ) →ₗ[k] Letters k (A×ℤ)) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,relativeWordCollapse_word33]
    cases w with
    | nil => rw [List.map_nil,corestrict_word,corestrict_word,map_zero]
    | cons a w =>
      cases w with
      | nil =>
        simp only [List.map_cons,List.map_nil,corestrict_word,relativeUnaryProjection33,
          LinearMap.comp_apply,LinearEquiv.coe_coe,relativeFrameLinear_single33,forget_single]
        rfl
      | cons b w =>
        simp only [List.map_cons,corestrict_word,map_zero]
  exact LinearMap.congr_fun H x

theorem relativeCollapse_taylor33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (fb : RelativePeriodArray33 (factor d) f)
    (fg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w+p)
    (x : Words k (A×ℤ)) : -- arbitrary Taylor degree p, not only degree zero
    relativeUnaryProjection33 d (taylor f x) =
      taylor (relativeFoldArray33 d f) (relativeWordCollapse33 d x) := by
  -- For general p, first prove the expansion whose cuts evaluate f.
  -- The same multiplication proof works because it uses only reading
  -- relative coefficients, not the degree of those coefficients.
  have blocks (L : List (List (A×ℤ))) :
      relativeWordCollapse33 d ((L.map (letter ∘ f)).prod) =
        (((L.map (List.map (relativeCollapseLabel33 d))).map (letter ∘ relativeFoldArray33 d f)).prod) := by
    induction L with
    | nil =>
      simpa only [List.map_nil,List.prod_nil,word_nil] using
        relativeWordCollapse_word33 (k:=k) (A:=B) d []
    | cons w L ih =>
      simp only [List.map_cons,List.prod_cons,Function.comp_apply]
      rw [relativeWordCollapse_mul33,relativeWordCollapse_letter33,
        relativeFold_read33 d g h p f fb fg,ih]
  have H : (relativeWordCollapse33 d).comp (expand f) =
      (expand (relativeFoldArray33 d f)).comp (relativeWordCollapse33 d) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,relativeWordCollapse_word33,
      expand_word,expand_word,cuts_map,map_list_sum,List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro L _
    exact blocks L
  have E := LinearMap.congr_fun H x
  have E' := congrArg (corestrict : Words k (RelativeBaseLabel33 d B) →ₗ[k] Letters k (RelativeBaseLabel33 d B)) E
  change corestrict (relativeWordCollapse33 d (expand f x)) =
    corestrict (expand (relativeFoldArray33 d f) (relativeWordCollapse33 d x)) at E'
  have lhs : corestrict (expand f x)=taylor f x := LinearMap.congr_fun (corestrict_expand f) x
  have rhs : corestrict (expand (relativeFoldArray33 d f) (relativeWordCollapse33 d x)) = _ :=
    LinearMap.congr_fun (corestrict_expand (relativeFoldArray33 d f)) (relativeWordCollapse33 d x)
  rw [relativeCollapse_corestrict33,lhs,rhs] at E'
  exact E'

#print axioms relativeCollapse_corestrict33
#print axioms relativeCollapse_taylor33
end HigherReconstruction.Characteristic.Unfold
