import D5ActualGlobalEndAlgebraScalar
import D5ActualUnitInclusionFromGlobalSection

/-! For the actual structure module on the same scheme, global
endomorphisms are literally multiplication by global structure
sections. Reading the multiplier means evaluating that same sheaf
endomorphism on 1 at the true top open. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable (X : Scheme.{u})

theorem nativeActualGlobalStructureRing_restrict_self (a : chartRing (⊤ : X.Opens)) :
    nativeActualOpenRingRestriction (⊤ : X.Opens) ⊤ le_top a = a := by
  let V : X.Opens := ⊤
  let f : op V ⟶ op V := (homOfLE (le_top : V ≤ ⊤)).op
  have h : f = 𝟙 (op V) := Subsingleton.elim _ _
  change (X.presheaf.map f).hom a = a
  have read : X.presheaf.map f = 𝟙 (X.presheaf.obj (op V)) :=
    (congrArg (fun g : op V ⟶ op V => X.presheaf.map g) h).trans (X.presheaf.map_id (op V))
  exact congrArg (fun q : X.presheaf.obj (op V) ⟶ X.presheaf.obj (op V) => q.hom a) read

theorem nativeActualGlobalStructureScalar_reads_on_unit (a : chartRing (⊤ : X.Opens)) :
    evalLinear (⊤ : X.Opens) (nativeStructureModule X)
      (nativeActualGlobalEnd_scalar (nativeStructureModule X) a) (1 : chartRing (⊤ : X.Opens)) = a := by
  rw [nativeActualGlobalEnd_scalar_reads]
  change nativeActualOpenRingRestriction (⊤ : X.Opens) ⊤ le_top a * 1 = a
  rw [mul_one, nativeActualGlobalStructureRing_restrict_self]

def nativeActualGlobalStructureEndRingEquiv : chartRing (⊤ : X.Opens) ≃+* End (nativeStructureModule X) where
  toFun := nativeActualGlobalEnd_scalar (nativeStructureModule X)
  invFun f := evalLinear (⊤ : X.Opens) (nativeStructureModule X) f (1 : chartRing (⊤ : X.Opens))
  left_inv := nativeActualGlobalStructureScalar_reads_on_unit X
  right_inv f := by
    apply nativeActualUnitArrow_eq_of_globalUnit (nativeStructureModule X)
    exact nativeActualGlobalStructureScalar_reads_on_unit X _
  map_mul' := (nativeActualGlobalEnd_scalarRingHom (nativeStructureModule X)).map_mul
  map_add' := (nativeActualGlobalEnd_scalarRingHom (nativeStructureModule X)).map_add

#print axioms nativeActualGlobalStructureRing_restrict_self
#print axioms nativeActualGlobalStructureScalar_reads_on_unit
#print axioms nativeActualGlobalStructureEndRingEquiv
end HigherReconstruction.D5ActualAffine
end
