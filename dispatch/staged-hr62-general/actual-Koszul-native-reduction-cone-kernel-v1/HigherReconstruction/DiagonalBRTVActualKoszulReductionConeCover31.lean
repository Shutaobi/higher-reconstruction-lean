import HigherReconstruction.DiagonalBRTVActualKoszulReductionConeRel31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionP31

/-! On the same actual native K cone, two Cover reduction units
give a Cover reduction unit. The kernel's primitive is the usual
actual cone primitive, with both corrected coordinates still in
their original ε/F relation submodules. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem nativeKoszulReductionConeCover31
    (hA : Cover (nativeKoszulReductionProjectionP31 A))
    (hB : Cover (nativeKoszulReductionProjectionP31 B)) :
    Cover (nativeKoszulReductionProjectionP31 (nativeKoszulCone31 f)) := by
  constructor
  · exact nativeKoszulReductionProjectionP_surj31 _
  · intro n x hx hp
    have hp' : x ∈ nativeKoszulReductionRel31 (nativeKoszulCone31 f) (n+1) :=
      (Submodule.Quotient.mk_eq_zero
        (nativeKoszulReductionRel31 (nativeKoszulCone31 f) (n+1))).1 hp
    obtain ⟨hb,ha⟩ := (nativeKoszulReductionRel_cone_iff31 f (n+1) x).1 hp'
    have hx₀ : B.base.cochain.d (n+1) x.1 + f.val.app (n+1+1) x.2 = 0 := congrArg Prod.fst hx
    have hx₁ : -A.base.cochain.d (n+1+1) x.2 = 0 := congrArg Prod.snd hx
    have ha' : (nativeKoszulReductionProjectionP31 A).app (n+1+1) x.2 = 0 :=
      (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A (n+1+1))).2 ha
    obtain ⟨a,had,haq⟩ := hA.acyclic (n+1) x.2 (neg_eq_zero.mp hx₁) ha'
    let b' := x.1 + f.val.app (n+1) a
    have hb' : B.base.cochain.d (n+1) b' = 0 := by
      change B.base.cochain.d (n+1) (x.1+f.val.app (n+1) a)=0
      rw [map_add,f.val.comm,had,hx₀]
    have hrel : a ∈ nativeKoszulReductionRel31 A (n+1) :=
      (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A (n+1))).1 haq
    have hbq : (nativeKoszulReductionProjectionP31 B).app (n+1) b' = 0 :=
      (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 B (n+1))).2
        (Submodule.add_mem _ hb (nativeKoszulReductionRel_map31 f (n+1) hrel))
    obtain ⟨b,hbd,hbq'⟩ := hB.acyclic n b' hb' hbq
    refine ⟨(b,-a),?_,?_⟩
    · apply Prod.ext
      · change B.base.cochain.d n b + f.val.app (n+1) (-a) = x.1
        rw [map_neg,hbd]
        exact add_neg_cancel_right _ _
      · change -A.base.cochain.d (n+1) (-a) = x.2
        rw [map_neg,neg_neg,had]
    · exact (Submodule.Quotient.mk_eq_zero
        (nativeKoszulReductionRel31 (nativeKoszulCone31 f) n)).2
        ((nativeKoszulReductionRel_cone_iff31 f n (b,-a)).2
          ⟨(Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 B n)).1 hbq',
            Submodule.neg_mem _ hrel⟩)

#print axioms nativeKoszulReductionConeCover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
