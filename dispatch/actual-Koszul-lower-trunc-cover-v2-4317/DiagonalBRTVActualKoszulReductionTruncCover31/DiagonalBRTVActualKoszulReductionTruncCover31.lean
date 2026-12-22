import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncAction31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionP31

/-! The same Cartier reduction-Cover persists under actual lower
good truncation. The exact relation kernel lifts along the genuine
strict quotient; in the one higher degree the truncation ideal
is zero, so a lifted kernel cycle is genuinely closed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeKoszulReductionRel_lift31 {A B : KoszulBounded31 F} (f : A ⟶ B)
    (h : ∀ i, Function.Surjective (f.val.app i)) (i : ℤ) (z : B.base.cochain.X i)
    (hz : z ∈ nativeKoszulReductionRel31 B i) :
    ∃ x : A.base.cochain.X i, x ∈ nativeKoszulReductionRel31 A i ∧ f.val.app i x = z := by
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  obtain ⟨u,hu⟩ := h i x
  obtain ⟨v,hv⟩ := h (i+1) y
  refine ⟨F • u + actualKoszulHPrev31 A i v,Submodule.add_mem _
    (nativeKoszulReductionRel_F31 A i u) (nativeKoszulReductionRel_hPrev31 A i v),?_⟩
  change f.val.app i (F • u+actualKoszulHPrev31 A i v) = F • x+actualKoszulHPrev31 B i y
  rw [map_add,map_smul,nativeKoszulChain_hPrev31,hu,hv]

theorem nativeKoszulReductionGoodTruncCover31 (A : KoszulBounded31 F) (a : ℤ)
    (hA : Cover (nativeKoszulReductionProjectionP31 A)) :
    Cover (nativeKoszulReductionProjectionP31 (actualKoszulGoodTrunc31 A a)) := by
  let T := actualKoszulGoodTrunc31 A a
  let p := actualKoszulGoodTruncProj31 A a
  constructor
  · exact nativeKoszulReductionProjectionP_surj31 T
  · intro n x hx hp
    by_cases hi : a ≤ n+1
    · have hr : x ∈ nativeKoszulReductionRel31 T (n+1) :=
        (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 T (n+1))).1 hp
      obtain ⟨y,hy,he⟩ := nativeKoszulReductionRel_lift31 p
        (nativeGoodTruncProj_surj31 A.base.cochain a) (n+1) x hr
      have hd : p.val.app (n+1+1) (A.base.cochain.d (n+1) y) = 0 := by
        rw [← p.val.comm,he,hx]
      have hd' : A.base.cochain.d (n+1) y = 0 := by
        have e := (Submodule.Quotient.mk_eq_zero
          (nativeGoodTruncIdeal31 A.base.cochain a (n+1+1))).1 hd
        rw [nativeGoodTruncIdeal31,if_neg (show ¬n+1+1<a by omega),
          if_neg (show n+1+1≠a by omega)] at e
        exact (Submodule.mem_bot (P k I)).mp e
      have hyq : (nativeKoszulReductionProjectionP31 A).app (n+1) y = 0 :=
        (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A (n+1))).2 hy
      obtain ⟨z,hz,hzq⟩ := hA.acyclic n y hd' hyq
      refine ⟨p.val.app n z,(p.val.comm n z).trans ((congrArg (p.val.app (n+1)) hz).trans he),?_⟩
      exact (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 T n)).2
        (nativeKoszulReductionRel_map31 p n
          ((Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A n)).1 hzq))
    · have hz : x=0 := @Subsingleton.elim _
        (nativeGoodTruncCochain_below31 A.base.cochain (show n+1<a by omega)) x 0
      exact ⟨0,(map_zero _).trans hz.symm,map_zero _⟩

#print axioms nativeKoszulReductionRel_lift31
#print axioms nativeKoszulReductionGoodTruncCover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
