import HigherReconstruction.DiagonalBRTVActualKoszulReductionP31
import HigherReconstruction.DiagonalBRTVLiteralKFreeCone31
import HigherReconstruction.DiagonalBRTVActualKoszulHPrev31

/-! For the actual free K extension K⊗C, the preceding ε-column
is (a,b) ↦ (0,a). Hence the exact reduction kernel is the old
Cartier relation in the first column and the whole second column.
If F is injective on the original P terms then that kernel has
the explicit cycle preimage (0,u). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] (F : P k I) (C : BoundedCoh (P k I))

theorem literalKFreeCone_hPrev_read31 (i : ℤ)
    (x : (literalKFreeCone31 F C).base.cochain.X (i+1)) :
    actualKoszulHPrev31 (literalKFreeCone31 F C) i x = (0,x.1) := by
  change castComponent (literalKFreeConeBase31 F C) (preDegree i (-1))
    (literalKFreeConeH31 F C (i+1) x) = (0,x.1)
  rw [literalKFreeConeH_read31,literalKFreeCone_cast31,map_zero,castComponent_trans]
  rfl

theorem nativeKoszulReductionRel_free_iff31 (i : ℤ)
    (x : (literalKFreeCone31 F C).base.cochain.X i) :
    x ∈ nativeKoszulReductionRel31 (literalKFreeCone31 F C) i ↔
      ∃ a : C.cochain.X i, F • a = x.1 := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    refine ⟨a.1,?_⟩
    change F • a.1 = F • a.1 + (actualKoszulHPrev31 (literalKFreeCone31 F C) i b).1
    rw [literalKFreeCone_hPrev_read31,add_zero]
  · rintro ⟨a,ha⟩
    refine Submodule.mem_sup.mpr ⟨F • (a,0),⟨(a,0),rfl⟩,
      actualKoszulHPrev31 (literalKFreeCone31 F C) i (x.2,0),⟨(x.2,0),rfl⟩,?_⟩
    rw [literalKFreeCone_hPrev_read31]
    exact Prod.ext (by change F • a + 0 = x.1; rw [add_zero,ha])
      (by change F • (0 : C.cochain.X (i+1)) + x.2 = x.2; rw [smul_zero,zero_add])

theorem nativeKoszulReductionFreeCover31
    (hF : ∀ i (x : C.cochain.X i), F • x = 0 → x = 0) :
    Cover (nativeKoszulReductionProjectionP31 (literalKFreeCone31 F C)) := by
  constructor
  · exact nativeKoszulReductionProjectionP_surj31 _
  · intro n x hx hp
    have hp' : x ∈ nativeKoszulReductionRel31 (literalKFreeCone31 F C) (n+1) :=
      (Submodule.Quotient.mk_eq_zero
        (nativeKoszulReductionRel31 (literalKFreeCone31 F C) (n+1))).1 hp
    obtain ⟨a,ha⟩ := (nativeKoszulReductionRel_free_iff31 F C (n+1) x).1 hp'
    have hc : C.cochain.d (n+1) x.1 + F • x.2 = 0 := congrArg Prod.fst hx
    have hc' : F • (C.cochain.d (n+1) a + x.2) = 0 := by rw [smul_add,← map_smul,ha,hc]
    have hb : -C.cochain.d (n+1) a = x.2 := neg_eq_iff_add_eq_zero.mpr (hF _ _ hc')
    refine ⟨(0,a),?_,?_⟩
    · change (literalKFreeConeBase31 F C).cochain.d n (0,a) = x
      rw [literalKFreeCone_d31]
      exact Prod.ext (by change C.cochain.d n 0 + F • a = x.1; rw [map_zero,zero_add,ha]) hb
    · exact (Submodule.Quotient.mk_eq_zero
        (nativeKoszulReductionRel31 (literalKFreeCone31 F C) n)).2
        ((nativeKoszulReductionRel_free_iff31 F C n (0,a)).2 ⟨0,smul_zero F⟩)

#print axioms literalKFreeCone_hPrev_read31
#print axioms nativeKoszulReductionRel_free_iff31
#print axioms nativeKoszulReductionFreeCover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
