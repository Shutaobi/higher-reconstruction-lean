import HigherReconstruction.HHBarNormalChains
import HigherReconstruction.HHBarGauge

/-!
# §4: Hom over Q from the *quotient* normalized complex

The equivariance and weight conditions refer to the actual normalized
module, not merely to its tensor presentation. Pulling back by the
quotient map identifies this space with the previously checked free
presentation and intertwines the ordinary dg Hom differential.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)


open HigherReconstruction.HHArityCone

variable (W : RightAct k R T)

def normalCochains (S : Type*) [AddCommGroup S] [Module k S] (p : ℤ) :
    Submodule k (NormalTerm M S Q →ₗ[k] T) where
  carrier := {F | (∀ z q, F (normalAct M q z) = W.act (P.π q) (F z)) ∧
    ∀ n : ℤ, n ≠ -p → ∀ z ∈ normalWeight P S n, F z = 0}
  zero_mem' := by
    constructor
    · intro z q; simp
    · intro _ _ _ _; rfl
  add_mem' := by
    intro F G hF hG
    constructor
    · intro z q
      simp only [LinearMap.add_apply,hF.1 z q,hG.1 z q,map_add]
    · intro n hn z hz
      simp only [LinearMap.add_apply,hF.2 n hn z hz,hG.2 n hn z hz,add_zero]
  smul_mem' := by
    intro a F hF
    constructor
    · intro z q
      simp only [LinearMap.smul_apply,hF.1 z q,map_smul]
    · intro n hn z hz
      simp only [LinearMap.smul_apply,hF.2 n hn z hz,smul_zero]

theorem normal_mem_iff (p : ℤ) (F : NormalTerm M S Q →ₗ[k] T) :
    F ∈ normalCochains P W S p ↔ F.comp (degenerate M S Q).mkQ ∈ freeCochains P W S p := by
  let L := (degenerate M S Q).mkQ
  constructor
  · intro h
    refine (mem_free P W).mpr ⟨fun x q r => h.1 (L (x ⊗ₜ[k] q)) r, ?_⟩
    intro s w q hw
    rcases hw with hw|hw
    · rw [LinearMap.comp_apply,degenerate_mkQ M s w q hw,map_zero]
    · have e := h.1 (L ((s ⊗ₜ[k] word w) ⊗ₜ[k] (1:Q))) q
      have z := h.2 _ hw _ ⟨_,weight_one P s w,rfl⟩
      change F (L ((s ⊗ₜ[k] word w) ⊗ₜ[k] ((1:Q)*q))) = _ at e
      rw [one_mul,z,map_zero] at e
      exact e
  · intro h
    constructor
    · intro z q
      have e : (F.comp L).comp (mulQ q) = (W.act (P.π q)).comp (F.comp L) := by
        apply free_ext
        intro s w r
        exact ((mem_free P W).mp h).1 _ r q
      induction z using Submodule.Quotient.induction_on with
      | _ z => exact LinearMap.congr_fun e z
    · intro n hn z hz
      obtain ⟨x,hx,rfl⟩ := hz
      have e : chainWeight P S n ≤ LinearMap.ker (F.comp L) := by
        apply Submodule.span_le.mpr
        rintro y ⟨s,w,a,hw,rfl⟩
        exact free_support P W p ⟨_,h⟩ s w a (hw ▸ hn)
      exact e hx

theorem normal_cochain_kernel {p : ℤ} (F : freeCochains P W S p) :
    degenerate M S Q ≤ LinearMap.ker F.val :=
  (degenerate_le_ker M _).mpr (fun s w q hw =>
    ((mem_free P W).mp F.property).2 s w q (.inl hw))

noncomputable def normalFreeIso (S : Type*) [AddCommGroup S] [Module k S] (p : ℤ) :
    normalCochains P W S p ≃ₗ[k] freeCochains P W S p where
  toFun F := ⟨F.val.comp (degenerate M S Q).mkQ, (normal_mem_iff P W p F.val).mp F.property⟩
  invFun F := ⟨(degenerate M S Q).liftQ F.val (normal_cochain_kernel P W F),
    (normal_mem_iff P W p _).mpr F.property⟩
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z => rfl
  right_inv F := Subtype.ext (by apply LinearMap.ext; intro z; rfl)
  map_add' F G := Subtype.ext (by apply LinearMap.ext; intro z; rfl)
  map_smul' a F := Subtype.ext (by apply LinearMap.ext; intro z; rfl)

noncomputable def normalHomD (p : ℤ) :
    normalCochains P W S p →ₗ[k] normalCochains P W S (p+1) :=
  (normalFreeIso P W S (p+1)).symm.toLinearMap.comp
    ((homD P U W p).comp (normalFreeIso P W S p).toLinearMap)

theorem normalHomD_formula (p : ℤ) (F : normalCochains P W S p) :
    (normalHomD P U W p F).val = koszulSign k (p+1) • F.val.comp (normalD P U) := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ z => exact LinearMap.congr_fun (homD_chainD P U W p (normalFreeIso P W S p F)) z

theorem normalHomD_comm (p : ℤ) (F : normalCochains P W S p) :
    normalFreeIso P W S (p+1) (normalHomD P U W p F) =
      homD P U W p (normalFreeIso P W S p F) := by
  simp [normalHomD]

theorem normalHomD_sq (p : ℤ) (F : normalCochains P W S p) :
    normalHomD P U W (p+1) (normalHomD P U W p F) = 0 := by
  apply (normalFreeIso P W S _).injective
  rw [normalHomD_comm,normalHomD_comm,homD_square,map_zero]

noncomputable def normalSystem : HHArityCone.System where
  V p := ↥(normalCochains P W S p)
  d p := (normalHomD P U W p).toAddMonoidHom
  sq p x := normalHomD_sq P U W p x

noncomputable def normalFreeChain : (normalSystem P U W).Hom (freeSystem P U W) where
  app p := (normalFreeIso P W S p).toLinearMap.toAddMonoidHom
  comm p F := normalHomD_comm P U W p F

noncomputable def normalFreeH (p : ℤ) :
    (normalSystem P U W).H p ≃+ (freeSystem P U W).H p :=
  AddEquiv.ofBijective ((normalFreeChain P U W).onH p)
    (componentwise_bijective (normalFreeChain P U W) (fun q => (normalFreeIso P W S q).bijective) p)

variable {B : Type*} {E : Model k B R}

/-- No derived-category identification is needed for this endpoint. H p
denotes the middle term in the slice p,p+1,p+2; hence the degree is p+1. -/
noncomputable def eq42Normal (t : Transition E M) (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) (p : ℤ) :
    (bar E (homActions U W)).H p ≃+ (normalSystem P U W).H p :=
  (t.comparison (homActions U W) minimal (unaryQuasi t minimal qi) p).symm.trans
    ((evalH U W M p).trans ((signedH P U W p).trans (normalFreeH P U W p).symm))

theorem eq42Normal_pull (t : Transition E M) (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) (p : ℤ)
    (x : (bar M (homActions U W)).H p) :
    eq42Normal P U W t minimal qi p ((t.pullback (homActions U W)).onH p x) =
      (normalFreeH P U W p).symm (signedH P U W p (evalH U W M p x)) := by
  let e := t.comparison (homActions U W) minimal (unaryQuasi t minimal qi) p
  change (normalFreeH P U W p).symm (signedH P U W p (evalH U W M p (e.symm (e x)))) = _
  rw [e.symm_apply_apply]

#print axioms eq42Normal_pull
#print axioms normal_mem_iff
#print axioms normalHomD_formula
#print axioms eq42Normal
end HigherReconstruction.HHBarMap

