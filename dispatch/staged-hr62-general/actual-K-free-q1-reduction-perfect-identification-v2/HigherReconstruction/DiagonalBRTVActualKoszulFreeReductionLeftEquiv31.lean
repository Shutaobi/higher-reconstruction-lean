import HigherReconstruction.DiagonalBRTVActualKoszulReductionFreeCover31

/-! The actual strict K-free extension reduces to Cᶦ/F Cᶦ in every
ordinary degree. The exact inverse takes [(a,0)] using the original
ε/F relation; this is no alternate Cartier quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] (F : P k I) (C : BoundedCoh (P k I))
set_option maxRecDepth 4300

local notation "W" => literalKFreeCone31 F C

def literalKFreeReductionModF31 (i : ℤ) : Submodule (P k I) (C.cochain.X i) :=
  LinearMap.range (F • (LinearMap.id : C.cochain.X i →ₗ[P k I] C.cochain.X i))

def literalKFreeReductionLeft31 (i : ℤ) :
    nativeKoszulReductionTerm31 (W) i →ₗ[P k I] (C.cochain.X i ⧸ literalKFreeReductionModF31 F C i) :=
  (nativeKoszulReductionRel31 (W) i).mapQ (literalKFreeReductionModF31 F C i)
    (LinearMap.fst (P k I) (C.cochain.X i) (C.cochain.X (i+1))) (by
      intro x hx
      obtain ⟨a,ha⟩ := (nativeKoszulReductionRel_free_iff31 F C i x).1 hx
      exact ⟨a,ha⟩)

def literalKFreeReductionRight31 (i : ℤ) :
    (C.cochain.X i ⧸ literalKFreeReductionModF31 F C i) →ₗ[P k I] nativeKoszulReductionTerm31 (W) i :=
  (literalKFreeReductionModF31 F C i).mapQ (nativeKoszulReductionRel31 (W) i)
    (LinearMap.inl (P k I) (C.cochain.X i) (C.cochain.X (i+1))) (by
      intro x hx
      obtain ⟨a,ha⟩ := hx
      exact (nativeKoszulReductionRel_free_iff31 F C i (x,0)).2 ⟨a,ha⟩)

def literalKFreeReductionLeftEquiv31 (i : ℤ) :
    nativeKoszulReductionTerm31 (W) i ≃ₗ[P k I] (C.cochain.X i ⧸ literalKFreeReductionModF31 F C i) where
  toLinearMap := literalKFreeReductionLeft31 F C i
  invFun := literalKFreeReductionRight31 F C i
  left_inv := by
    intro y
    obtain ⟨x,rfl⟩ := (nativeKoszulReductionRel31 (W) i).mkQ_surjective y
    let w : (W).base.cochain.X i := (x.1,0)
    change (nativeKoszulReductionRel31 (W) i).mkQ w = (nativeKoszulReductionRel31 (W) i).mkQ x
    have hsub : x - w ∈ nativeKoszulReductionRel31 (W) i := by
      apply (nativeKoszulReductionRel_free_iff31 F C i _).2
      refine ⟨0,?_⟩
      change F • (0 : C.cochain.X i) = x.1 - x.1
      rw [smul_zero,sub_self]
    have hz := (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 (W) i)).2 hsub
    change (nativeKoszulReductionRel31 (W) i).mkQ (x - w) = 0 at hz
    rw [map_sub,sub_eq_zero] at hz
    exact hz.symm
  right_inv := by
    intro y
    obtain ⟨x,rfl⟩ := (literalKFreeReductionModF31 F C i).mkQ_surjective y
    rfl

theorem literalKFreeReductionLeftEquiv_read31 (i : ℤ) (x : (W).base.cochain.X i) :
    literalKFreeReductionLeftEquiv31 F C i ((nativeKoszulReductionRel31 (W) i).mkQ x) =
      (literalKFreeReductionModF31 F C i).mkQ x.1 := rfl

#print axioms literalKFreeReductionLeftEquiv31
#print axioms literalKFreeReductionLeftEquiv_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
