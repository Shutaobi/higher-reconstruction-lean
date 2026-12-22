import HigherReconstruction.HHBarSimple
import HigherReconstruction.HHBarFreeDifferential
import HigherReconstruction.HHBarDG

/-!
# §4 (4.2): ordinary dg Hom sign and the exact external input

The global sign between precomposition and the standard Hom differential
is removed by (-1)^(p(p+1)/2). This is a chain isomorphism, not merely
equality of dimensions. It applies to negative p as well.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarDesuspension HigherReconstruction.BarMarked
  HigherReconstruction.HHArityCone HigherReconstruction.Spine.Coefficients

variable {k A B R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Q)
  (U : RightAct k R S) (W : RightAct k R T)

open scoped TensorProduct

/-- Weights on the full free complex, not just at the evaluation q=1. -/
theorem free_support (p : ℤ) (F : freeCochains P W S p) (s : S) (w : List B) (a : B)
    (off : degree N.g w + (N.g a + 1) ≠ -p) :
    F.val ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)) = 0 := by
  obtain ⟨h,h'⟩ := (mem_free P W).mp F.property
  by_cases ha : N.g a = -1
  · exact h' s w _ (.inr (by omega))
  · have e := h (s ⊗ₜ[k] word w) 1 (P.unsuspend (Finsupp.single a 1))
    rwa [one_mul,P.proj,N.projGrade a ha,map_zero,LinearMap.zero_apply] at e

def homPhase (p : ℤ) : ℤ := p*(p+1)/2

theorem homPhase_step (p : ℤ) : homPhase (p+1) = homPhase p + (p+1) := by
  unfold homPhase
  rw [show (p+1)*((p+1)+1) = p*(p+1)+2*(p+1) by ring]
  omega

noncomputable def signedIso (S : Type*) [AddCommGroup S] [Module k S] (p : ℤ) :
    barCochains k S T N.g N.u p ≃ₗ[k] freeCochains P W S p where
  toFun x := koszulSign k (homPhase p) • freeIso P W S p x
  invFun y := (freeIso P W S p).symm (koszulSign k (homPhase p) • y)
  left_inv x := by
    exact (congrArg (freeIso P W S p).symm (sign_smul_involutive (k:=k) (homPhase p)
      (freeIso P W S p x))).trans ((freeIso P W S p).symm_apply_apply x)
  right_inv y := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    exact sign_smul_involutive (k:=k) (homPhase p) y
  map_add' x y := by rw [map_add,smul_add]
  map_smul' r x := by rw [map_smul,RingHom.id_apply,smul_comm]

theorem signedIso_comm (p : ℤ) (x : barCochains k S T N.g N.u p) :
    signedIso P W S (p+1) (barD U W N p x) =
      homD P U W p (signedIso P W S p x) := by
  change koszulSign k (homPhase (p+1)) • freeIso P W S (p+1) (barD U W N p x) =
    homD P U W p (koszulSign k (homPhase p) • freeIso P W S p x)
  rw [map_smul,homD_extend,smul_smul,homPhase_step,koszulSign_add]

noncomputable def freeSystem : HHArityCone.System where
  V p := ↥(freeCochains P W S p)
  d p := (homD P U W p).toAddMonoidHom
  sq p x := homD_square P U W p x

noncomputable def signedChain : (evaluatedSystem U W N).Hom (freeSystem P U W) where
  app p := (signedIso P W S p).toLinearMap.toAddMonoidHom
  comm p x := by
    change signedIso P W S (p+1) (barD U W N p x) = homD P U W p (signedIso P W S p x)
    exact signedIso_comm P U W p x

noncomputable def signedH (p : ℤ) :
    (evaluatedSystem U W N).H p ≃+ (freeSystem P U W).H p :=
  AddEquiv.ofBijective ((signedChain P U W).onH p)
    (componentwise_bijective (signedChain P U W)
      (fun q => (signedIso P W S q).bijective) p)

/-- Remaining external theorem only concerns the free Q-bar complex,
*not* the A∞ cochains, pullback, evaluation, or change of sign. -/
noncomputable def eq42Free (t : Transition M N) (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) {Ext : Type*} (resolution : (freeSystem P U W).H p ≃ Ext) :
    (bar M (homActions U W)).H p ≃ Ext :=
  eq42 U W t minimal qi p ((signedH P U W p).toEquiv.trans resolution)

theorem eq42Free_pull (t : Transition M N) (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) {Ext : Type*} (resolution : (freeSystem P U W).H p ≃ Ext)
    (x : (bar N (homActions U W)).H p) :
    eq42Free P U W t minimal qi p resolution ((t.pullback (homActions U W)).onH p x) =
      resolution (signedH P U W p (evalH U W N p x)) :=
  eq42_pull U W t minimal qi p ((signedH P U W p).toEquiv.trans resolution) x

theorem eq42Free_leaf (t : Transition M N) (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) {I : Type*} {Ext : I → Type*} (i : I)
    (resolution : (freeSystem P U W).H p ≃ Ext i) :
    FiniteFactors Ext ((bar M (homActions U W)).slice p) :=
  .simple i (eq42Free P U W t minimal qi p resolution)

end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.free_support
#print axioms HigherReconstruction.HHBarMap.signedIso_comm
#print axioms HigherReconstruction.HHBarMap.eq42Free
#print axioms HigherReconstruction.HHBarMap.eq42Free_pull
#print axioms HigherReconstruction.HHBarMap.eq42Free_leaf

#print axioms HigherReconstruction.HHBarMap.DGSide.dQ_product

