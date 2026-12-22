import HigherReconstruction.DiagonalBRTVActualKoszulAcyclicHomotopyRetract31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictHomotopy31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictRepresentatives31

/-! A true isomorphism of original projective Cohs H⁰ labels preserves
acyclicity of the original underlying K complex. The homotopy retract
is read from actual strict representatives, not from q₁. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohs_acyclic_of_HZeroIso31
    (e : (⟨A⟩ : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F)) ≅ ⟨B⟩)
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain := by
  let J := actualKoszulCohsStrictToHZero31 F
  obtain ⟨f,hf⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B) e.hom
  obtain ⟨g,hg⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=B) (B:=A) e.inv
  change J.map f = e.hom at hf
  change J.map g = e.inv at hg
  have hr : J.map (f ≫ g) = J.map (𝟙 A) := by
    rw [J.map_comp,hf,hg,e.hom_inv_id,J.map_id]
  have hw := actualKoszulCohsHZero_strictClassHomotopy31 (f ≫ g) (𝟙 A) hr
  exact nativeKoszulAcyclic_of_strictHomotopyRetract31 f g hw hB

#print axioms actualKoszulCohs_acyclic_of_HZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
