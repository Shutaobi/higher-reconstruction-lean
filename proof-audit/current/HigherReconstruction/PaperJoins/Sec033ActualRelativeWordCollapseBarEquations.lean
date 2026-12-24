import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldReunfoldAllGradedArrays
import HigherReconstruction.HHBarUnfoldLaws

/-! Remark 3.3: converse folding of the actual integer bar equations.
The word projection retains q residues as base labels, forgetting only
the fixed central degree-two period. It is surjective and transports
the exact original insertion and Taylor expansion. Thus the folded
parity data satisfy the actual A-infinity identities, not postulates. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600

def relativeCollapseLabel33 (d : Bool) (a : A×ℤ) : RelativeBaseLabel33 d A :=
  (relativeFrameEquiv33 d a).1

def relativeCollapseMonoid33 (d : Bool) : FreeMonoid (A×ℤ) →* FreeMonoid (RelativeBaseLabel33 d A) where
  toFun w := FreeMonoid.ofList ((FreeMonoid.toList w).map (relativeCollapseLabel33 d))
  map_one' := rfl
  map_mul' := by
    intro a b
    rw [FreeMonoid.toList_mul,List.map_append]
    rfl

def relativeWordCollapse33 (d : Bool) : Words k (A×ℤ) →ₗ[k] Words k (RelativeBaseLabel33 d A) :=
  Finsupp.lmapDomain k k (relativeCollapseMonoid33 d)

theorem relativeWordCollapse_word33 (d : Bool) (w : List (A×ℤ)) :
    relativeWordCollapse33 (k:=k) d (word w) = word (w.map (relativeCollapseLabel33 d)) :=
  Finsupp.mapDomain_single

theorem relativeWordCollapse_mul33 (d : Bool) (x y : Words k (A×ℤ)) :
    relativeWordCollapse33 d (x*y) = relativeWordCollapse33 d x * relativeWordCollapse33 d y :=
  map_mul (MonoidAlgebra.mapDomainRingHom k (relativeCollapseMonoid33 d)) x y

theorem relativeWordCollapse_letter33 (d : Bool) (x : Letters k (A×ℤ)) :
    relativeWordCollapse33 d (letter x) = letter (forget (relativeFrameLinear33 d x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [letter_single,map_smul,relativeWordCollapse_word33,relativeFrameLinear_single33,
      forget_single,letter_single]
    rfl

theorem relativeCollapseLabel_parity33 (d : Bool) (g : A→ℤ) (a : A×ℤ) :
    relativeBaseGrade33 d g (relativeCollapseLabel33 d a) ≡ wt d g a [ZMOD 2] := by
  have h := relativeFrame_grade33 d g a
  change relativeBaseGrade33 d g (relativeCollapseLabel33 d a) +
    2*(relativeFrameEquiv33 d a).2=wt d g a at h
  unfold Int.ModEq
  omega

private theorem relativeCollapse_sign33 (d : Bool) (g : A→ℤ) (w : List (A×ℤ)) :
    koszulSign k (degree (wt d g) w) =
      koszulSign k (degree (relativeBaseGrade33 d g) (w.map (relativeCollapseLabel33 d))) := by
  apply sign_congr
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [degree,List.map_cons,List.sum_cons]
    exact (relativeCollapseLabel_parity33 d g a).symm.add ih

/-- The coefficient projection is the actual folded Taylor coefficient
on all words, not only the chosen ground representatives. -/
theorem relativeFold_read33 (d : Bool) (g : A→ℤ) (h : B→ℤ) (p : ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (hb : RelativePeriodArray33 (factor d) f)
    (hg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w+p)
    (w : List (A×ℤ)) :
    forget (relativeFrameLinear33 d (f w)) =
      relativeFoldArray33 d f (w.map (relativeCollapseLabel33 d)) := by
  have e := congrArg forget (congrFun (relativeArray_reconstruct33 d g h p f hb hg)
    (w.map (relativeFrameEquiv33 d)))
  rw [forget_lift,even_sign,one_smul] at e
  have he : (w.map (relativeFrameEquiv33 d)).map (relativeFrameEquiv33 d).symm=w := by
    simp only [List.map_map,Function.comp_def,Equiv.symm_apply_apply]
    change List.map id w=w
    simp
  change forget (relativeFrameLinear33 d (f ((w.map (relativeFrameEquiv33 d)).map
    (relativeFrameEquiv33 d).symm))) =
      relativeFoldArray33 d f ((w.map (relativeFrameEquiv33 d)).map Prod.fst) at e
  rw [he,List.map_map] at e
  exact e

private theorem relativeCollapse_blocks33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (hb : RelativePeriodArray33 (factor d) f)
    (hg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w)
    (L : List (List (A×ℤ))) :
    relativeWordCollapse33 d ((L.map (letter ∘ f)).prod) =
      (((L.map (List.map (relativeCollapseLabel33 d))).map (letter ∘ relativeFoldArray33 d f)).prod) := by
  induction L with
  | nil =>
    simpa only [List.map_nil,List.prod_nil,word_nil] using
      relativeWordCollapse_word33 (k:=k) (A:=B) d []
  | cons w L ih =>
    simp only [List.map_cons,List.prod_cons,Function.comp_apply]
    rw [relativeWordCollapse_mul33,relativeWordCollapse_letter33,
      relativeFold_read33 d g h 0 f hb (by intro w a ha; rw [add_zero]; exact hg w a ha),ih]

theorem relativeCollapse_expand33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (f : List (A×ℤ)→Letters k (B×ℤ))
    (hb : RelativePeriodArray33 (factor d) f)
    (hg : ∀ w b,b∈(f w).support → wt d h b=degree (wt d g) w)
    (x : Words k (A×ℤ)) :
    relativeWordCollapse33 d (expand f x) =
      expand (relativeFoldArray33 d f) (relativeWordCollapse33 d x) := by
  have H : (relativeWordCollapse33 d).comp (expand f) =
    (expand (relativeFoldArray33 d f)).comp (relativeWordCollapse33 d) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,relativeWordCollapse_word33,expand_word,expand_word,cuts_map]
    rw [map_list_sum,List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    exact relativeCollapse_blocks33 d g h f hb hg p
  exact LinearMap.congr_fun H x

theorem relativeCollapse_insert33 (d : Bool) (g : A→ℤ)
    (m : List (A×ℤ)→Letters k (A×ℤ))
    (hb : RelativePeriodArray33 (factor d) m)
    (hg : ∀ w b,b∈(m w).support → wt d g b=degree (wt d g) w+1)
    (x : Words k (A×ℤ)) :
    relativeWordCollapse33 d (insertionBar (wt d g) m x) =
      insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m) (relativeWordCollapse33 d x) := by
  have H : (relativeWordCollapse33 d).comp (insertionBar (wt d g) m) =
    (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m)).comp (relativeWordCollapse33 d) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,relativeWordCollapse_word33,
      insertionBar_word,insertionBar_word,sites_map,map_list_sum,List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,b,r⟩ _
    change relativeWordCollapse33 d (koszulSign k (degree (wt d g) l) •
      (word l*letter (m b)*word r)) =
        koszulSign k (degree (relativeBaseGrade33 d g) (l.map (relativeCollapseLabel33 d))) •
          (word (l.map (relativeCollapseLabel33 d)) *
            letter (relativeFoldArray33 d m (b.map (relativeCollapseLabel33 d))) *
            word (r.map (relativeCollapseLabel33 d)))
    rw [map_smul,relativeCollapse_sign33,relativeWordCollapse_mul33,relativeWordCollapse_mul33,
      relativeWordCollapse_word33,relativeWordCollapse_word33,relativeWordCollapse_letter33,
      relativeFold_read33 d g g 1 m hb hg]
  exact LinearMap.congr_fun H x

theorem relativeWordCollapse_surjective33 (d : Bool) :
    Function.Surjective (relativeWordCollapse33 (k:=k) (A:=A) d) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩:=hx
    obtain ⟨b,hb⟩:=hy
    exact ⟨a+b,by rw [map_add,ha,hb]⟩
  | single v r =>
    let w := (FreeMonoid.toList v).map (fun a => (relativeFrameEquiv33 d).symm (a,0))
    refine ⟨r • word w,?_⟩
    rw [map_smul,relativeWordCollapse_word33]
    have e : w.map (relativeCollapseLabel33 d)=FreeMonoid.toList v := by
      simp only [w,List.map_map,Function.comp_def,relativeCollapseLabel33,
        Equiv.apply_symm_apply]
      change List.map id (FreeMonoid.toList v)=FreeMonoid.toList v
      simp
    rw [e]
    change r • Finsupp.single (FreeMonoid.ofList (FreeMonoid.toList v)) (1:k) = _
    simp

#print axioms relativeFold_read33
#print axioms relativeCollapse_expand33
#print axioms relativeCollapse_insert33
#print axioms relativeWordCollapse_surjective33
end HigherReconstruction.Characteristic.Unfold
