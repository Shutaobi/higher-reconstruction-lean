import HigherReconstruction.HHBarDegreeZero

/-!
# §4: identification H⁰(Q) ≃ₐ R via the chosen minimal coordinates

The additional hypothesis is only the literal linear bijection from
the source's unsuspended degree zero to R. Everything at the target,
including the ideal of coboundaries, is derived from this and the given
strict A∞ quasi-isomorphism.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

namespace Model

def zeroLetters (E : Model k B R) : Submodule k (Letters k B) :=
  Finsupp.supported k k {a | E.g a = -1}

def zeroCoordinates (E : Model k B R) : E.zeroLetters →ₗ[k] R :=
  E.proj.comp E.zeroLetters.subtype

theorem mem_zeroLetters (E : Model k B R) (x : Letters k B) :
    x ∈ E.zeroLetters ↔ ∀ a ∈ x.support, E.g a = -1 :=
  Finsupp.mem_supported k x

end Model

theorem transition_proj (t : Transition E M) (x : Letters k B) : M.proj (unary t.f x) = E.proj x := by
  have e : M.proj.comp (unary t.f) = E.proj := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply,unary_single]
    by_cases h : E.g a = -1
    · exact t.id0 a h
    · rw [E.projGrade a h]
      apply M.proj_kill
      intro b hb
      rw [t.grade [a] (by simp) b hb]
      simpa [degree]
  exact LinearMap.congr_fun e x

namespace DGSide

variable (P) (t : Transition E M) (minimal : E.d₁ = 0)
  (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap)))

include t in
theorem projectHZero_surj (sur : Function.Surjective E.zeroCoordinates) :
    Function.Surjective P.projectHZero := by
  intro r
  obtain ⟨x,rfl⟩ := sur r
  have hw : P.unsuspend (unary t.f x.val) ∈ P.weight 0 := by
    apply P.weight_vec
    intro a ha
    have e := t.iGrade.pure ((E.mem_zeroLetters _).mp x.property) a ha
    omega
  refine ⟨P.classZero ⟨_,hw⟩,?_⟩
  rw [projectHZero_class]
  exact (P.proj _).trans (transition_proj t x.val)

include minimal qi t in
theorem projectHZero_inj (inj : Function.Injective E.zeroCoordinates) :
    Function.Injective P.projectHZero := by
  apply (injective_iff_map_eq_zero P.projectHZero).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := P.classZero_surjective z
  rw [P.projectHZero_class] at hz
  rw [P.classZero_boundary]
  obtain ⟨T⟩ := t.split minimal (unaryQuasi t minimal qi)
  let y := P.unsuspend.symm x.val
  have sy : P.unsuspend y = x.val := P.unsuspend.apply_symm_apply x.val
  have hy : ∀ a ∈ y.support, M.g a = -1 := P.pure_desuspension (i:=0) (x:=x.val) x.property
  have dy : M.d₁ y = 0 := by
    apply P.unsuspend.injective
    have e := P.dQ_apply y
    rw [sy,P.degreeZero_cycle] at e
    rw [map_zero]
    exact neg_eq_zero.mp e.symm
  have dh := T.dh y
  rw [dy,map_zero,add_zero] at dh
  have py : M.proj y = 0 := by rw [← P.proj,sy,hz]
  have pr : E.proj (T.r y) = 0 := by
    have ph : M.proj (M.d₁ (T.h y)) = 0 := by
      have e := P.π_dQ (P.unsuspend (T.h y))
      rw [P.dQ_apply,map_neg,P.proj] at e
      exact neg_eq_zero.mp e
    rw [dh,map_sub,py,transition_proj,zero_sub,neg_eq_zero] at ph
    exact ph
  have hr : T.r y ∈ E.zeroLetters := by
    apply (E.mem_zeroLetters _).mpr
    intro a ha
    simpa only [add_zero] using T.rGrade.pure hy a ha
  have er : (⟨T.r y,hr⟩ : E.zeroLetters) = 0 := inj (pr.trans (map_zero E.zeroCoordinates).symm)
  have er' : T.r y = 0 := congrArg Subtype.val er
  rw [er',map_zero,sub_zero] at dh
  refine ⟨-P.unsuspend (T.h y),?_,?_⟩
  · apply Submodule.neg_mem
    apply P.weight_vec
    intro a ha
    have e := T.hGrade.pure hy a ha
    omega
  · rw [map_neg,P.dQ_apply,dh,neg_neg,sy]

include t minimal qi in
noncomputable def hZeroEquiv (coordinates : Function.Bijective E.zeroCoordinates) : P.HZero ≃ₐ[k] R :=
  AlgEquiv.ofBijective P.projectHZero
    ⟨P.projectHZero_inj t minimal qi coordinates.1,P.projectHZero_surj t coordinates.2⟩

theorem hZeroEquiv_class (coordinates : Function.Bijective E.zeroCoordinates) (x : P.degreeZero) :
    P.hZeroEquiv t minimal qi coordinates (P.classZero x) = P.π x.val := rfl

#print axioms projectHZero_surj
#print axioms projectHZero_inj
#print axioms hZeroEquiv
#print axioms hZeroEquiv_class

end DGSide
end HigherReconstruction.HHBarMap

