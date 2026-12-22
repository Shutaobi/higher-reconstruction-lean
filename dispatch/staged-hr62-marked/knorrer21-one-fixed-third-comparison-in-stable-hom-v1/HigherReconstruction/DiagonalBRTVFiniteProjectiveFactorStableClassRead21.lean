import HigherReconstruction.D5GeoStableHom

/-! Read an actual finite-projective factor in the original
stable Hom quotient. A finite free retract gives precisely a
Via generator of the already-frozen quotient submodule. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through

universe u
variable {R X Y J : Type u} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup J] [Module R J] [Module.Projective R J] [Module.Finite R J]

theorem mkQ_eq_of_finiteProjectiveFactor21
    (f g : X →ₗ[R] Y) (i : X →ₗ[R] J) (p : J →ₗ[R] Y) (h : f-g = p.comp i) :
    (nulls R X Y).mkQ f = (nulls R X Y).mkQ g := by
  obtain ⟨n,a,b,_,_,hab⟩ := Module.Finite.exists_comp_eq_id_of_projective R J
  letI : Module.Free R (Fin n → R) := Module.Free.of_basis (Pi.basisFun R (Fin n))
  have hv : Via (f-g) := by
    refine ⟨(Fin n → R),inferInstance,inferInstance,inferInstance,inferInstance,b.comp i,p.comp a,?_⟩
    intro z
    change p (a (b (i z))) = (f-g) z
    exact (congrArg (fun y : J => p y) (LinearMap.congr_fun hab (i z))).trans
      (LinearMap.congr_fun h.symm z)
  have hm : f-g ∈ nulls R X Y := Submodule.subset_span hv
  have hz : (nulls R X Y).mkQ (f-g) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

#print axioms mkQ_eq_of_finiteProjectiveFactor21
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
end
