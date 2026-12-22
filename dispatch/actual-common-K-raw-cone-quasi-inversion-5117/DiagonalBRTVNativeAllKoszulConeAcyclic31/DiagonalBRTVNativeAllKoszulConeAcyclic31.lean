import HigherReconstruction.DiagonalBRTVActualKoszulCone31

/-! Acyclicity of the actual signed strict K cone is precisely
the original underlying-chain quasi-isomorphism condition, for
all bounded K objects, not just projective ones. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeAllKoszulCone_acyclic_iff31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    Acyclic (nativeKoszulCone31 f).base.cochain ↔ quasi31 F f := by
  change Acyclic (chainCone31 (show A.base ⟶ B.base from f.val)).cochain ↔ quasi31 F f
  exact chainCone31_acyclic_iff f.val

#print axioms nativeAllKoszulCone_acyclic_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
