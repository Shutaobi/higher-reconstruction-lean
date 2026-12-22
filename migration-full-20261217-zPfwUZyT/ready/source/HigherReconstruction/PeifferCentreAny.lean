import HigherReconstruction.PeifferCentreElement

/-! # §5.2, arbitrary central g on the actual algebra A

Neither a choice of parameter in the geometric base nor its lift is
needed for the equality of radicals. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
universe u
variable (k : Type u) {T A : Type u} [Field k] [CommRing T] [Ring A]
  [Algebra k T] [Algebra k A] [Algebra T A] [IsScalarTower k T A]
  [IsNoetherianRing T] [Module.Finite T A]
set_option maxHeartbeats 800000

theorem any_centre (g : Subalgebra.center T A) (h : g.val ∈ Ring.jacobson A)
    [Module.Finite k (A ⧸ LinearMap.range (LinearMap.mulLeft k g.val))] :
    Ideal.jacobson (⊥ : Ideal (Subalgebra.center T A)) = (Ideal.span {g}).radical := by
  let Z := Subalgebra.center T A
  letI : Algebra Z A := Z.val.toRingHom.toAlgebra'
    (fun z x => (Subalgebra.mem_center_iff.mp z.property x).symm)
  letI : IsScalarTower T Z A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower k Z A := IsScalarTower.of_algebraMap_eq
    (fun _ => rfl)
  haveI : IsNoetherian Z A := isNoetherian_of_tower T inferInstance
  haveI : Module.Finite k (A ⧸ LinearMap.range (LinearMap.lsmul Z A g)) :=
    (inferInstance : Module.Finite k (A ⧸ LinearMap.range (LinearMap.mulLeft k g.val)))
  exact faithful_principal k (T:=Z) (A:=A) (fun _ _ e => Subtype.ext e) g
    (central_jacobson g h)

#print axioms any_centre
end HigherReconstruction.ResidueDual.Series

