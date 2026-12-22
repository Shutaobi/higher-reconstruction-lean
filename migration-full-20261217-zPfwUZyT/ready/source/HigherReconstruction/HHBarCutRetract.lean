import HigherReconstruction.HHBarCutUnary

/-!
# §4: the unary quasi-isomorphism after good truncation

A homogeneous deformation retract of the given unary comparison
descends to the good truncation. The homotopy has a minus sign
because b₁ on the suspension is minus the dg differential.
-/

namespace HigherReconstruction.HHBarMap.DGSide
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

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


variable (J : Word.GradedRetract E.g M.g (unary t.f) M.d₁)

noncomputable def backQ : Q →ₗ[k] Letters k B := J.r.comp P.unsuspend.symm.toLinearMap

noncomputable def homotopyQ : Q →ₗ[k] Q :=
  -(P.unsuspend.toLinearMap.comp (J.h.comp P.unsuspend.symm.toLinearMap))

theorem backQ_mk (x : Letters k A) : P.backQ t J (P.unsuspend x) = J.r x := by
  rw [backQ,LinearMap.comp_apply,LinearEquiv.coe_coe,P.unsuspend.symm_apply_apply]

theorem homotopyQ_mk (x : Letters k A) : P.homotopyQ t J (P.unsuspend x) = -P.unsuspend (J.h x) := by
  rw [homotopyQ,LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.coe_coe,P.unsuspend.symm_apply_apply]

theorem backQ_grade {i : ℤ} {x : Q} (hx : x ∈ P.weight i) :
    ∀ a ∈ (P.backQ t J x).support, E.g a = i-1 := by
  intro a ha
  have e := J.rGrade.pure (P.pure_desuspension hx) a ha
  omega

theorem homotopyQ_grade {i : ℤ} {x : Q} (hx : x ∈ P.weight i) :
    P.homotopyQ t J x ∈ P.weight (i-1) := by
  rw [homotopyQ,LinearMap.neg_apply]
  apply Submodule.neg_mem
  apply P.weight_vec
  intro a ha
  have e := J.hGrade.pure (P.pure_desuspension hx) a ha
  omega

theorem backQ_d (x : Q) : P.backQ t J (P.dQ x) = 0 := by
  obtain ⟨y,rfl⟩ := P.unsuspend.surjective x
  rw [dQ_apply,map_neg,backQ_mk,J.rb,neg_zero]

theorem homotopyQ_eq (x : Q) : P.dQ (P.homotopyQ t J x) + P.homotopyQ t J (P.dQ x) =
    x - P.unaryQ t (P.backQ t J x) := by
  obtain ⟨y,rfl⟩ := P.unsuspend.surjective x
  rw [homotopyQ_mk,map_neg,dQ_apply,dQ_apply,map_neg,homotopyQ_mk,neg_neg,neg_neg,
    ← map_add,J.dh,map_sub,backQ_mk]
  rfl

theorem backQ_descend : P.discard c ≤ LinearMap.ker ((letterStage E c).comp (P.backQ t J)) := by
  apply P.discard_le c
  · intro i lt x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [LinearMap.comp_apply,letterStage_val,ZeroMemClass.coe_zero]
    exact letterCut_killed _ _ _ (fun a ha => by rw [P.backQ_grade t J hx a ha]; omega)
  · intro x _
    rw [LinearMap.mem_ker,LinearMap.comp_apply,P.backQ_d,map_zero]

theorem homotopyQ_descend : P.discard c ≤ (P.discard c).comap (P.homotopyQ t J) := by
  apply P.discard_le c
  · intro i lt x hx
    exact P.drop_low c (P.homotopyQ_grade t J hx) (by omega)
  · intro x hx
    exact P.drop_low c (P.homotopyQ_grade t J (P.dQ_grade hx)) (by omega)

noncomputable def backCut : P.Trunc c →ₗ[k] retained E c :=
  P.descend c _ (P.backQ_descend c t J)

noncomputable def homotopyCut : P.Trunc c →ₗ[k] P.Trunc c :=
  P.induce c _ (P.homotopyQ_descend c t J)

theorem backCut_mk (x : Q) : P.backCut c t J (P.projCut c x) =
    letterStage E c (P.backQ t J x) := rfl

theorem homotopyCut_mk (x : Q) : P.homotopyCut c t J (P.projCut c x) =
    P.projCut c (P.homotopyQ t J x) := rfl

theorem homotopyCut_grade {i : ℤ} {x : P.Trunc c} (hx : x ∈ P.truncW c i) :
    P.homotopyCut c t J x ∈ P.truncW c (i-1) := by
  obtain ⟨y,hy,rfl⟩ := P.trunc_repr c hx
  exact P.trunc_mem c (P.homotopyQ_grade t J hy)

theorem backCut_unary (x : retained E c) : P.backCut c t J (P.unaryCut c t x) = x := by
  rw [unaryCut_apply,backCut_mk,unaryQ,LinearMap.comp_apply,LinearEquiv.coe_coe,
    backQ_mk,J.ri,letterStage_id]

theorem backCut_d (x : P.Trunc c) : P.backCut c t J (P.truncD c x) = 0 := by
  obtain ⟨y,rfl⟩ := P.projCut_surj c x
  rw [truncD_mk,backCut_mk,backQ_d,map_zero]

theorem homotopyCut_unary (x : retained E c) : P.homotopyCut c t J (P.unaryCut c t x) = 0 := by
  rw [unaryCut_apply,homotopyCut_mk,unaryQ,LinearMap.comp_apply,LinearEquiv.coe_coe,
    homotopyQ_mk,J.hi,map_zero,neg_zero,map_zero]

theorem homotopyCut_eq (x : P.Trunc c) :
    P.truncD c (P.homotopyCut c t J x) + P.homotopyCut c t J (P.truncD c x) =
      x - P.unaryCut c t (P.backCut c t J x) := by
  obtain ⟨y,rfl⟩ := P.projCut_surj c x
  rw [homotopyCut_mk,truncD_mk,truncD_mk,homotopyCut_mk,backCut_mk,unaryCut_stage,
    ← map_add,homotopyQ_eq,map_sub]

include J in
theorem unaryCut_quasi : Quasi 0 (P.truncD c) (P.unaryCut c t) where
  inj x _ y e := by
    have h := congrArg (P.backCut c t J) e
    rw [backCut_unary,backCut_d] at h
    exact ⟨0,h⟩
  surj y hy := by
    have h := P.homotopyCut_eq c t J y
    rw [hy,map_zero,add_zero] at h
    exact ⟨P.backCut c t J y,rfl,P.homotopyCut c t J y,by rw [h]; abel⟩

theorem unaryCut_bijective (minimal : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M t.amap))) :
    Function.Bijective (Unary.onH (P.unaryCut_chain c t minimal)) := by
  obtain ⟨J⟩ := t.split minimal (unaryQuasi t minimal qi)
  exact (Unary.bijective_iff _).mpr (P.unaryCut_quasi c t J)

#print axioms homotopyCut_eq
#print axioms unaryCut_bijective
end HigherReconstruction.HHBarMap.DGSide

