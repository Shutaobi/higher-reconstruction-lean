import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31

/-! The genuine first Drinfeld acyclic subcategory is closed under the same native projective cone. A map between two acyclic underlying bounded complexes is actually quasi. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulQuasi_of_acyclicEndpoints31 {A B : KoszulBounded31 F} (f : A ⟶ B)
    (hA : Acyclic A.base.cochain) (hB : Acyclic B.base.cochain) : quasi31 F f := by
  constructor
  · intro i y hy
    obtain ⟨z,hz⟩ := hB i y hy
    refine ⟨0,map_zero _,z,?_⟩
    change f.val.app (i+1) 0 + B.base.cochain.d i z = y
    rw [map_zero,zero_add,hz]
  · intro i x hx _
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
    exact hA j x hx

theorem actualKoszulCohsProjectiveCone_acyclicEndpoints31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)
    (hA : Acyclic A.val.base.cochain) (hB : Acyclic B.val.base.cochain) :
    Acyclic (actualKoszulCohsProjectiveCone31 f).val.base.cochain :=
  (actualKoszulCohsProjectiveCone_acyclic_iff31 f).mpr
    (actualKoszulQuasi_of_acyclicEndpoints31 (show A.val ⟶ B.val from f) hA hB)

#print axioms actualKoszulQuasi_of_acyclicEndpoints31
#print axioms actualKoszulCohsProjectiveCone_acyclicEndpoints31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
