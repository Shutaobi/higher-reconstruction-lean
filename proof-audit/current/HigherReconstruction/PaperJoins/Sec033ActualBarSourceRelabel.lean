import HigherReconstruction.PaperJoins.Sec033ActualRelativeCollapseCorestrictAndTaylor
import HigherReconstruction.PeifferCountReadClasses

/-! Literal change of LABELS (not of scalar field) on algebraic bar words.
The same underlying all-word maps are transported by one degree-preserving
basis bijection. No Hamel basis of a completed ring is descended. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
open HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B C : Type*} [Field k]
set_option maxHeartbeats 1000000
set_option maxRecDepth 3300

def labelWordMonoid33 (e : A→B) : FreeMonoid A →* FreeMonoid B where
  toFun w := FreeMonoid.ofList ((FreeMonoid.toList w).map e)
  map_one' := rfl
  map_mul' x y := by rw [FreeMonoid.toList_mul,List.map_append]; rfl

def labelWord33 (e : A→B) : Words k A →ₗ[k] Words k B :=
  Finsupp.lmapDomain k k (labelWordMonoid33 e)

theorem labelWord_word33 (e : A→B) (w : List A) :
    labelWord33 (k:=k) e (word w)=word (w.map e) := Finsupp.mapDomain_single

theorem labelWord_mul33 (e : A→B) (x y : Words k A) :
    labelWord33 e (x*y)=labelWord33 e x*labelWord33 e y :=
  map_mul (MonoidAlgebra.mapDomainRingHom k (labelWordMonoid33 e)) x y

theorem labelWord_letter33 (e : A≃B) (x : Letters k A) :
    labelWord33 e (letter x) = letter ((Finsupp.domLCongr e : Letters k A ≃ₗ[k] Letters k B) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [letter_single,map_smul,labelWord_word33,Finsupp.domLCongr_single,letter_single]
    rfl

theorem labelWord_inj33 (e : A≃B) : Function.Injective (labelWord33 (k:=k) e) := by
  have H : (labelWord33 (k:=k) e.symm).comp (labelWord33 (k:=k) e) = LinearMap.id := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,labelWord_word33,labelWord_word33,LinearMap.id_apply,List.map_map]
    simp
  intro x y h
  have h' := congrArg (labelWord33 (k:=k) e.symm) h
  change ((labelWord33 e.symm).comp (labelWord33 e)) x =
    ((labelWord33 e.symm).comp (labelWord33 e)) y at h'
  rwa [H,LinearMap.id_apply,LinearMap.id_apply] at h'

theorem degree_label33 (e : A→B) (g : B→ℤ) (w : List A) :
    degree (g∘e) w=degree g (w.map e) := by
  simp [degree,List.map_map,Function.comp_def]

def labelSite33 (e : A→B) (p : ThreePieces A) : ThreePieces B :=
  (p.1.map e,p.2.1.map e,p.2.2.map e)

private theorem labelSite_inverse33 (e : A≃B) (p : ThreePieces A) :
    labelSite33 e.symm (labelSite33 e p)=p := by
  rcases p with ⟨l,m,r⟩
  simp [labelSite33,List.map_map,Function.comp_def]

theorem labelSites_perm33 (e : A≃B) (w : List A) :
    ((insertionSites w).map (labelSite33 e)).Perm (insertionSites (w.map e)) := by
  apply (List.perm_ext_iff_of_nodup ((insertionSites_nodup w).map
    (Function.LeftInverse.injective (labelSite_inverse33 e))) (insertionSites_nodup _)).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨⟨l,m,r⟩,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨he,hne⟩ := mem_insertionSites.mp ht
    apply mem_insertionSites.mpr
    refine ⟨?_,?_⟩
    · simpa [labelSite33,List.map_append] using congrArg (List.map e) he
    · simpa [labelSite33] using hne
  · intro hp
    obtain ⟨he,hne⟩ := mem_insertionSites.mp hp
    refine List.mem_map.mpr ⟨labelSite33 e.symm p,?_,?_⟩
    · apply mem_insertionSites.mpr
      refine ⟨?_,?_⟩
      · simpa [labelSite33,List.map_append,List.map_map,Function.comp_def] using
          congrArg (List.map e.symm) he
      · simpa [labelSite33] using hne
    · exact labelSite_inverse33 e.symm p

def opsRelabel33 (e : A≃B) (m : Ops k B) : Ops k A :=
  fun w=>(Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m (w.map e))

theorem labelInsertAt33 (e : A≃B) (g : B→ℤ) (m : Ops k B) (p : ThreePieces A) :
    labelWord33 e (insertAt (g∘e) (opsRelabel33 e m) p) =
      insertAt g m (labelSite33 e p) := by
  rcases p with ⟨l,w,r⟩
  simp only [insertAt,map_smul,labelWord_mul33,labelWord_word33,labelWord_letter33,
    opsRelabel33,labelSite33,degree_label33]
  change koszulSign k (degree g (l.map e)) •
    (word (l.map e) * letter ((Finsupp.domLCongr e : Letters k A ≃ₗ[k] Letters k B)
      ((Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m (w.map e)))) *
      word (r.map e)) = _
  have H : (Finsupp.domLCongr e : Letters k A ≃ₗ[k] Letters k B)
      ((Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m (w.map e))) = m (w.map e) := by
    ext b
    change m (w.map e) (e (e.symm b)) = m (w.map e) b
    rw [e.apply_symm_apply]
  rw [H]

theorem labelInsertion_word33 (e : A≃B) (g : B→ℤ) (m : Ops k B) (w : List A) :
    labelWord33 e (insertionBar (g∘e) (opsRelabel33 e m) (word w)) =
      insertionBar g m (word (w.map e)) := by
  rw [insertionBar_word,map_list_sum,List.map_map,insertionBar_word]
  have H : (insertionSites w).map (labelWord33 e ∘ insertAt (g∘e) (opsRelabel33 e m)) =
      ((insertionSites w).map (labelSite33 e)).map (insertAt g m) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    exact labelInsertAt33 e g m a
  rw [H]
  exact ((labelSites_perm33 e w).map (insertAt g m)).sum_eq

theorem labelInsertion_all33 (e : A≃B) (g : B→ℤ) (m : Ops k B) (x : Words k A) :
    labelWord33 e (insertionBar (g∘e) (opsRelabel33 e m) x) =
      insertionBar g m (labelWord33 e x) := by
  have H : (labelWord33 e).comp (insertionBar (g∘e) (opsRelabel33 e m)) =
      (insertionBar g m).comp (labelWord33 e) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,labelWord_word33]
    exact labelInsertion_word33 e g m w
  exact LinearMap.congr_fun H x

theorem minimal_relabel33 (e : A≃B) (g : B→ℤ) (m : Ops k B)
    (hm : Minimal g m) : Minimal (g∘e) (opsRelabel33 e m) := by
  refine ⟨?_,?_,?_,?_⟩
  · change (Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m [])=0
    rw [hm.empty,map_zero]
  · intro a
    change (Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m [e a])=0
    rw [hm.unary,map_zero]
  · intro w a ha
    have hcoeff := Finsupp.mem_support_iff.mp ha
    change m (w.map e) (e a) ≠ 0 at hcoeff
    change g (e a) = BarTriangular.degree (g∘e) w+1
    rw [degree_label33]
    exact hm.grade _ _ (Finsupp.mem_support_iff.mpr hcoeff)
  · intro w
    apply labelWord_inj33 e
    rw [labelInsertion_all33,labelInsertion_all33,labelWord_word33,hm.square,map_zero]

theorem expand_relabel_word33 (e : A≃B) (f : List B→Letters k C) (w : List A) :
    expand (fun v=>f (v.map e)) (word w) = expand f (word (w.map e)) := by
  rw [expand_word,expand_word,Characteristic.Unfold.cuts_map]
  simp only [List.map_map,Function.comp_def]

theorem expand_relabel_all33 (e : A≃B) (f : List B→Letters k C) (x : Words k A) :
    expand (fun v=>f (v.map e)) x = expand f (labelWord33 e x) := by
  have H : expand (fun v=>f (v.map e)) = (expand f).comp (labelWord33 e) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,labelWord_word33]
    exact expand_relabel_word33 e f w
  exact LinearMap.congr_fun H x

#print axioms labelWord_inj33
#print axioms labelSites_perm33
#print axioms labelInsertion_all33
#print axioms minimal_relabel33
#print axioms expand_relabel_all33
end HigherReconstruction.ContactDescent.Small.Bridge
