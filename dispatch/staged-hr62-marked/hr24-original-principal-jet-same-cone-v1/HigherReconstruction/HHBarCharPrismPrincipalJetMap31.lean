import HigherReconstruction.HHBarCharPrismPrincipalJetTerms31

/-! Map the actual principal jet terms along the original linear map.
The defining quotient relation is still an r-multiple, not a flatness input. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v

variable {R : Type u} [CommRing R] (D E : Cochain.{u,v} R) (r : R) (i j : ℤ)

theorem principalScalarReduction_eq_iff_rsub31 (x y : D.X i) :
    principalScalarReduction31 D r i x = principalScalarReduction31 D r i y ↔
      ∃ a : D.X i, r • a = x - y := by
  constructor
  · intro h
    have hzero : principalScalarReduction31 D r i (x - y) = 0 := by
      rw [map_sub, h, sub_self]
    exact (principalScalarSub_mem31 D r i (x - y)).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hzero)
  · intro h
    have hzero : principalScalarReduction31 D r i (x - y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((principalScalarSub_mem31 D r i (x - y)).mpr h)
    rwa [map_sub, sub_eq_zero] at hzero

private def principalScalarJetBaseMap31 (g : D.X i →ₗ[R] E.X j) :
    principalScalarTerm31 D r i →ₗ[R] principalScalarTerm31 E r j :=
  (principalScalarSub31 D r i).liftQ ((principalScalarSub31 E r j).mkQ.comp g) (by
    intro x hx
    obtain ⟨a, ha⟩ := (principalScalarSub_mem31 D r i x).mp hx
    apply LinearMap.mem_ker.mpr
    change (principalScalarSub31 E r j).mkQ (g x) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (principalScalarSub_mem31 E r j (g x)).mpr
      ⟨g a, (map_smul g r a).symm.trans (congrArg g ha)⟩)

def principalScalarJetTermMap31 (g : D.X i →ₗ[R] E.X j) :
    principalScalarTerm31 D r i →ₗ[R ⧸ principalScalarIdeal31 r] principalScalarTerm31 E r j where
  toFun := principalScalarJetBaseMap31 D E r i j g
  map_add' := (principalScalarJetBaseMap31 D E r i j g).map_add
  map_smul' a x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := (principalScalarSub31 D r i).mkQ_surjective x
    change principalScalarJetBaseMap31 D E r i j g
        (Ideal.Quotient.mk (principalScalarIdeal31 r) b • principalScalarReduction31 D r i y) =
      Ideal.Quotient.mk (principalScalarIdeal31 r) b • principalScalarReduction31 E r j (g y)
    rw [← (principalScalarReduction31 D r i).map_smulₛₗ,
      ← (principalScalarReduction31 E r j).map_smulₛₗ]
    change (principalScalarSub31 E r j).mkQ (g (b • y)) = (principalScalarSub31 E r j).mkQ (b • g y)
    rw [map_smul]

theorem principalScalarJetTermMap_mk31 (g : D.X i →ₗ[R] E.X j) (x : D.X i) :
    principalScalarJetTermMap31 D E r i j g (principalScalarReduction31 D r i x) =
      principalScalarReduction31 E r j (g x) := rfl

#print axioms principalScalarReduction_eq_iff_rsub31
#print axioms principalScalarJetTermMap31
#print axioms principalScalarJetTermMap_mk31
end HigherReconstruction.DiagonalTower
