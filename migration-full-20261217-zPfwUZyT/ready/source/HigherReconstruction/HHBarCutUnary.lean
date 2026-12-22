import HigherReconstruction.HHBarGoodCut
import HigherReconstruction.BarStageRestriction

/-!
# §4: factoring the unary map through the retained minimal letters

The basis of E has suspended weights. Thus a bottom degree c in Q
corresponds to the cutoff c−1 in the word and letter projections.
The target is the good quotient, not the image of a naive letter cut.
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


def retained (E : Model k B R) (c : ℤ) : Submodule k (Letters k B) :=
  Finsupp.supported k k {a | c-1 ≤ E.g a}

theorem mem_retained (E : Model k B R) (c : ℤ) (x : Letters k B) :
    x ∈ retained E c ↔ ∀ a ∈ x.support, c-1 ≤ E.g a := Finsupp.mem_supported k x

noncomputable def letterStage (E : Model k B R) (c : ℤ) :
    Letters k B →ₗ[k] retained E c :=
  (letterCut E.g (c-1)).codRestrict _ (fun x => (mem_retained E c _).mpr
    fun _ ha => (letterCut_support _ _ x ha).2)

theorem letterStage_val (E : Model k B R) (c : ℤ) (x : Letters k B) :
    (letterStage E c x).val = letterCut E.g (c-1) x := rfl

theorem letterStage_id (E : Model k B R) (c : ℤ) (x : retained E c) :
    letterStage E c x.val = x :=
  Subtype.ext (letterCut_fixed _ _ _ ((mem_retained E c _).mp x.property))

noncomputable def unaryQ : Letters k B →ₗ[k] Q := P.unsuspend.toLinearMap.comp (unary t.f)

theorem unaryQ_mem {i : ℤ} {x : Letters k B} (hx : ∀ a ∈ x.support, E.g a = i-1) :
    P.unaryQ t x ∈ P.weight i := by
  apply P.weight_vec
  intro b hb
  have e := t.iGrade.pure hx b hb
  omega

theorem unaryQ_d (minimal : E.d₁ = 0) (x : Letters k B) : P.dQ (P.unaryQ t x) = 0 := by
  change P.dQ (P.unsuspend (unary t.f x)) = 0
  rw [P.dQ_apply,t.iCycle minimal,map_zero,neg_zero]

theorem proj_unsuspend_cut (x : Letters k A) :
    P.projCut c (P.unsuspend (letterCut M.g (c-1) x)) = P.projCut c (P.unsuspend x) := by
  let F := (P.projCut c).toLinearMap.comp P.unsuspend.toLinearMap
  have e : F.comp (letterCut M.g (c-1)) = F := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply]
    by_cases keep : c-1 ≤ M.g a
    · rw [letterCut_fixed _ _ _ (fun b hb => by
        obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
        exact keep)]
    · rw [letterCut_killed _ _ _ (fun b hb => by
        obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
        exact lt_of_not_ge keep),map_zero]
      exact (P.projCut_below c (by omega : M.g a+1 < c) (P.atom_weight a)).symm
  exact LinearMap.congr_fun e x

noncomputable def unaryCut : retained E c →ₗ[k] P.Trunc c :=
  (P.projCut c).toLinearMap.comp ((P.unaryQ t).comp (retained E c).subtype)

theorem unaryCut_apply (x : retained E c) :
    P.unaryCut c t x = P.projCut c (P.unaryQ t x.val) := rfl

theorem unaryCut_stage (x : Letters k B) :
    P.unaryCut c t (letterStage E c x) = P.projCut c (P.unaryQ t x) := by
  have e : (P.unaryCut c t).comp (letterStage E c) = (P.projCut c).toLinearMap.comp (P.unaryQ t) := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply,unaryCut_apply,letterStage_val,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    by_cases keep : c-1 ≤ E.g a
    · rw [letterCut_fixed _ _ _ (fun b hb => by
        obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
        exact keep)]
    · rw [letterCut_killed _ _ _ (fun b hb => by
        obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
        exact lt_of_not_ge keep),map_zero,map_zero]
      symm
      apply P.projCut_below c (by omega : E.g a+1 < c)
      apply P.unaryQ_mem t
      intro b hb
      obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
      omega
  exact LinearMap.congr_fun e x

theorem unaryCut_chain (minimal : E.d₁ = 0) :
    (P.truncD c).comp (P.unaryCut c t) = (P.unaryCut c t).comp (0 : retained E c →ₗ[k] retained E c) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,unaryCut_apply,truncD_mk,unaryQ_d P t minimal,map_zero,
    LinearMap.comp_zero,LinearMap.zero_apply]

theorem unaryCut_unit :
    P.unaryCut c t (letterStage E c (Finsupp.single E.u 1)) = 1 := by
  rw [P.unaryCut_stage,unaryQ,LinearMap.comp_apply,LinearEquiv.coe_coe,t.iUnit,P.one,map_one]

#print axioms unaryCut_stage
#print axioms unaryCut_chain
#print axioms unaryCut_unit
end HigherReconstruction.HHBarMap.DGSide

