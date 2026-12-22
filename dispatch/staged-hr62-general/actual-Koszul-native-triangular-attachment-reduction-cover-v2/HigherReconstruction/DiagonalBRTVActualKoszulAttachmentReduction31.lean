import HigherReconstruction.DiagonalBRTVActualKoszulAttachmentAction31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionConeRel31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionP31

/-! The actual Cartier reduction-Cover property survives the same
strict attachment. Its kernel is the product of the two old literal
relation kernels. The mixed first column is already controlled by
the actual arrow into Cone(f), hence it preserves those relations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B E : KoszulBounded31 F} {f : A ⟶ B} (b : E ⟶ nativeKoszulCone31 f)

theorem nativeKoszulAtt_hPrev_read31 (i : ℤ) (x : (nativeKoszulAtt31 b).base.cochain.X (i+1)) :
    actualKoszulHPrev31 (nativeKoszulAtt31 b) i x =
      (actualKoszulHPrev31 A i x.1,actualKoszulHPrev31 E i x.2) := by
  change castComponent (nativeKoszulAttBase31 b) (preDegree i (-1))
    (nativeKoszulAttH31 b (i+1) x) = _
  rw [nativeKoszulAtt_h31,nativeKoszulAtt_cast31]
  rfl

theorem nativeKoszulReductionRel_att_iff31 (i : ℤ) (x : (nativeKoszulAtt31 b).base.cochain.X i) :
    x ∈ nativeKoszulReductionRel31 (nativeKoszulAtt31 b) i ↔
      x.1 ∈ nativeKoszulReductionRel31 A i ∧ x.2 ∈ nativeKoszulReductionRel31 E i := by
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    change (F • u.1 + (actualKoszulHPrev31 (nativeKoszulAtt31 b) i v).1) ∈
        nativeKoszulReductionRel31 A i ∧
      (F • u.2 + (actualKoszulHPrev31 (nativeKoszulAtt31 b) i v).2) ∈
        nativeKoszulReductionRel31 E i
    rw [nativeKoszulAtt_hPrev_read31]
    exact ⟨Submodule.add_mem _ (nativeKoszulReductionRel_F31 A i u.1)
      (nativeKoszulReductionRel_hPrev31 A i v.1),
      Submodule.add_mem _ (nativeKoszulReductionRel_F31 E i u.2)
        (nativeKoszulReductionRel_hPrev31 E i v.2)⟩
  · rintro ⟨hA,hE⟩
    obtain ⟨p,hp,q,hq,hx⟩ := Submodule.mem_sup.mp hA
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    obtain ⟨r,hr,t,ht,hy⟩ := Submodule.mem_sup.mp hE
    obtain ⟨a,rfl⟩ := hr
    obtain ⟨c,rfl⟩ := ht
    refine Submodule.mem_sup.mpr ⟨F • (u,a),⟨(u,a),rfl⟩,
      actualKoszulHPrev31 (nativeKoszulAtt31 b) i (v,c),⟨(v,c),rfl⟩,?_⟩
    rw [nativeKoszulAtt_hPrev_read31]
    exact Prod.ext hx hy

theorem nativeKoszulReductionAttCover31
    (hA : Cover (nativeKoszulReductionProjectionP31 A))
    (hE : Cover (nativeKoszulReductionProjectionP31 E)) :
    Cover (nativeKoszulReductionProjectionP31 (nativeKoszulAtt31 b)) := by
  constructor
  · exact nativeKoszulReductionProjectionP_surj31 _
  · intro n x hx hp
    have hp' : x ∈ nativeKoszulReductionRel31 (nativeKoszulAtt31 b) (n+1) :=
      (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 (nativeKoszulAtt31 b) (n+1))).1 hp
    obtain ⟨ha,he⟩ := (nativeKoszulReductionRel_att_iff31 b (n+1) x).1 hp'
    have hxa : A.base.cochain.d (n+1) x.1 + nativeKoszulAttSecond31 b (n+1) x.2 = 0 := congrArg Prod.fst hx
    have hxe : E.base.cochain.d (n+1) x.2 = 0 := congrArg Prod.snd hx
    have he' : (nativeKoszulReductionProjectionP31 E).app (n+1) x.2 = 0 :=
      (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 E (n+1))).2 he
    obtain ⟨v,hvd,hvq⟩ := hE.acyclic n x.2 hxe he'
    have hv : v ∈ nativeKoszulReductionRel31 E n :=
      (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 E n)).1 hvq
    have hv' : nativeKoszulAttSecond31 b n v ∈ nativeKoszulReductionRel31 A (n+1) :=
      ((nativeKoszulReductionRel_cone_iff31 f n (b.val.app n v)).1
        (nativeKoszulReductionRel_map31 b n hv)).2
    let y : A.base.cochain.X (n+1) := x.1 - nativeKoszulAttSecond31 b n v
    have hyd : A.base.cochain.d (n+1) y = 0 := by
      have hh := congrArg (fun z : A.base.cochain.X ((n+1)+1) => -z)
        (nativeKoszulAttSecond_d31 b n v)
      change -(-A.base.cochain.d (n+1) (nativeKoszulAttSecond31 b n v)) =
        -nativeKoszulAttSecond31 b (n+1) (E.base.cochain.d n v) at hh
      rw [neg_neg,hvd] at hh
      change A.base.cochain.d (n+1) (x.1-nativeKoszulAttSecond31 b n v) = 0
      rw [map_sub,hh,sub_neg_eq_add,hxa]
    have hyq : (nativeKoszulReductionProjectionP31 A).app (n+1) y = 0 :=
      (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A (n+1))).2 (Submodule.sub_mem _ ha hv')
    obtain ⟨u,hud,huq⟩ := hA.acyclic n y hyd hyq
    refine ⟨(u,v),?_,?_⟩
    · apply Prod.ext
      · change A.base.cochain.d n u + nativeKoszulAttSecond31 b n v = x.1
        rw [hud]
        exact sub_add_cancel _ _
      · exact hvd
    · exact (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 (nativeKoszulAtt31 b) n)).2
        ((nativeKoszulReductionRel_att_iff31 b n (u,v)).2
          ⟨(Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A n)).1 huq,hv⟩)

#print axioms nativeKoszulAtt_hPrev_read31
#print axioms nativeKoszulReductionRel_att_iff31
#print axioms nativeKoszulReductionAttCover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
