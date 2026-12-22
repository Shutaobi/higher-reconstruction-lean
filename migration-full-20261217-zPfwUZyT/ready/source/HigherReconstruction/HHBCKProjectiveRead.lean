import HigherReconstruction.HHBCKCone
import HigherReconstruction.HHBCKColocal
import HigherReconstruction.HHBCKLocalize

/-! Direct localization read for any resolution whose grading is
internal. Here both lifting and faithfulness are proved on the cone of an
arbitrary quasi-isomorphism, not merely the chosen augmentation. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory BarCoderivation BarDesuspension
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {K X Y : Obj P}
    (proj : K.dg.KProjective) (f : Closed X Y) (q : quasi P (asClass f))
include proj q

theorem closed_lift (g : Closed K Y) :
    ∃ b : Closed K X, asClass b ≫ asClass f = asClass g := by
  let F := g.f.prod (0 : K.V →ₗ[k] X.V)
  have hF : K.dg.GrMap f.cone 0 F := by
    constructor
    · intro x a
      change (g.f (K.dg.action.act a x),(0:X.V)) =
        (Y.dg.action.act a (g.f x),X.dg.action.act a 0)
      rw [g.graded.1,map_zero]
    · intro i z hz
      exact ⟨g.graded.2 i z hz,Submodule.zero_mem _⟩
  have cl (x : K.V) : f.cone.δ (F x) = koszulSign k 0 • F (K.dg.δ x) := by
    rw [sign_zero,one_smul]
    change (Y.dg.δ (g.f x) + f.f 0, -X.dg.δ 0) = (g.f (K.dg.δ x),(0:X.V))
    rw [map_zero,map_zero,g.chain,add_zero,neg_zero]
  obtain ⟨G,hG,e⟩ := proj _ f.cone (f.cone_acyclic q) 0 F hF cl
  have he (x : K.V) :
      (Y.dg.δ (G x).1 + f.f (G x).2 + (G (K.dg.δ x)).1,
       -X.dg.δ (G x).2 + (G (K.dg.δ x)).2) = (g.f x,(0:X.V)) := by
    have z := e x
    rw [show (0:ℤ)-1 = -1 by omega,sign_neg_one,neg_smul,one_smul,sub_neg_eq_add] at z
    exact z
  let b : Closed K X :=
    { f := (LinearMap.snd k Y.V X.V).comp G
      graded := ⟨fun x a => congrArg Prod.snd (hG.1 x a), fun i x hx => by
        have h := ((f.cone_grade _ _).mp (hG.2 i x hx)).2
        rwa [show i+(0-1)+1=i+0 by omega] at h⟩
      chain := fun x => neg_add_eq_zero.mp (Prod.mk.inj (he x)).2 }
  refine ⟨b, Eq.symm ?_⟩
  change asClass g = asClass (b.comp f)
  apply (class_eq_iff _ _).mpr
  refine ⟨(LinearMap.fst k Y.V X.V).comp G,⟨fun x a => congrArg Prod.fst (hG.1 x a),
    fun i x hx => ?_⟩,fun x => ?_⟩
  · have h := ((f.cone_grade _ _).mp (hG.2 i x hx)).1
    rwa [show (0:ℤ)-1 = -1 by omega] at h
  · change g.f x - f.f (G x).2 = Y.dg.δ (G x).1 + (G (K.dg.δ x)).1
    rw [← (Prod.mk.inj (he x)).1]
    abel

theorem closed_detect (a b : Closed K X)
    (ab : asClass a ≫ asClass f = asClass b ≫ asClass f) :
    asClass a = asClass b := by
  change asClass (a.comp f) = asClass (b.comp f) at ab
  obtain ⟨H,hH,eh⟩ := (class_eq_iff _ _).mp ab
  let F := (-H).prod (a.f-b.f)
  have hF : K.dg.GrMap f.cone (-1) F := by
    constructor
    · intro z r
      rw [Closed.cone_act]
      simp only [F,LinearMap.prod_apply,Pi.prod,LinearMap.neg_apply,LinearMap.sub_apply,
        hH.1,a.graded.1,b.graded.1,map_neg,map_sub]
    · intro i z hz
      rw [Closed.cone_grade]
      refine ⟨Submodule.neg_mem _ (hH.2 i z hz),?_⟩
      rw [show i+(-1)+1=i+0 by omega]
      exact Submodule.sub_mem _ (a.graded.2 i z hz) (b.graded.2 i z hz)
  have cl (x : K.V) : f.cone.δ (F x) = koszulSign k (-1) • F (K.dg.δ x) := by
    rw [sign_neg_one,neg_one_smul]
    change (Y.dg.δ (-H x) + f.f (a.f x-b.f x),-X.dg.δ (a.f x-b.f x)) =
      (-(-H (K.dg.δ x)),-(a.f (K.dg.δ x)-b.f (K.dg.δ x)))
    have h := eh x
    change f.f (a.f x) - f.f (b.f x) = Y.dg.δ (H x) + H (K.dg.δ x) at h
    rw [map_neg,map_sub,h,neg_add_cancel_left,neg_neg,map_sub,a.chain,b.chain]
  obtain ⟨G,hG,e⟩ := proj _ f.cone (f.cone_acyclic q) (-1) F hF cl
  apply (class_eq_iff _ _).mpr
  refine ⟨-((LinearMap.snd k Y.V X.V).comp G),⟨fun x r => ?_,fun i x hx => ?_⟩,
    fun x => ?_⟩
  · change -(G (K.dg.action.act r x)).2 = X.dg.action.act r (-(G x).2)
    rw [hG.1,Closed.cone_act,map_neg]
  · have h := ((f.cone_grade _ _).mp (hG.2 i x hx)).2
    rw [show i+(-1-1)+1=i+(-1) by omega] at h
    exact Submodule.neg_mem _ h
  · have z := e x
    rw [show koszulSign k (-1-1) = 1 by unfold koszulSign; rw [if_pos (by decide)],one_smul] at z
    have hz := congrArg Prod.snd z
    change -X.dg.δ (G x).2 - (G (K.dg.δ x)).2 = a.f x - b.f x at hz
    change a.f x - b.f x = X.dg.δ (-(G x).2) + -(G (K.dg.δ x)).2
    rw [map_neg,← hz,sub_eq_add_neg]

omit q in
theorem projective_post : Colocal.postBij (quasi P) K := by
  intro V W w hw
  induction w using Quotient.inductionOn with
  | _ w =>
    constructor
    · intro a b e
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b => exact closed_detect proj w hw a b e
    · intro g
      induction g using Quotient.inductionOn with
      | _ g =>
        obtain ⟨b,eb⟩ := closed_lift proj w hw g
        exact ⟨asClass b,eb⟩

omit q in
theorem projective_read (W : Obj P) :
    Function.Bijective (fun g : K ⟶ W => (L P).map g) :=
  Colocal.hom_bijective (quasi P) K (projective_post proj) W

variable {S : Type u} [AddCommGroup S] [Module k S] {U : RightAct k R S}

omit q proj in
theorem resolution_read (R₀ : Resolution P U) (h : iSupIndep R₀.dg.weight) (W : Obj P) :
    Function.Bijective (fun g : resolutionObj R₀ h ⟶ W => (L P).map g) :=
  projective_read (K:=resolutionObj R₀ h) R₀.projective W

#print axioms closed_lift
#print axioms closed_detect
#print axioms projective_post
#print axioms projective_read
#print axioms resolution_read

end HigherReconstruction.HHBarMap.LiteralK
end
