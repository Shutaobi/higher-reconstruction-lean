import HigherReconstruction.DiagonalBRTVNativeTargetConeRotationSourceAlignment31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVLiteralStalkShiftOneSignNormalization21

/-! Reuse the original 2012 rotation projection and section on the
same target-inclusion cone, now with the checked signed integral shift.
Read the middle map and the last negative map in the literal chain
models. These are native cycle-level maps, not morphisms of a supplied
geometric distinguished triangle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Cochain)
universe u
variable {R : Type u} [CommRing R]

abbrev actualNativeRotationCone31 {A B : BoundedCoh R} (f : A ⟶ B) : BoundedCoh R :=
  chainCone31 (actualNativeChainConeTargetInclusion31 f)

def actualNativeRotationProject31 {A B : BoundedCoh R} (f : A ⟶ B) :
    actualNativeRotationCone31 f ⟶ nativeShift31 A 1 :=
  (show actualNativeRotationCone31 f ⟶ shiftOne31 A from
    NativeCone31.targetInCone31_project (ofChain (A:=A) (B:=B) f).val
      (ofChain (A:=A) (B:=B) f).property) ≫ (actualNativeShiftOneOldToIntegralIso31 A).hom

def actualNativeRotationSection31 {A B : BoundedCoh R} (f : A ⟶ B) :
    nativeShift31 A 1 ⟶ actualNativeRotationCone31 f :=
  (actualNativeShiftOneOldToIntegralIso31 A).inv ≫
    (show shiftOne31 A ⟶ actualNativeRotationCone31 f from
      NativeCone31.targetInCone31_section (ofChain (A:=A) (B:=B) f).val
        (ofChain (A:=A) (B:=B) f).property)

private theorem actualNativeRotation_chain_ext31 {A B : Cochain.{u,u} R}
    {p q : Chain A B} (h : ∀ i x, p.app i x = q.app i x) : p = q := by
  have h' : p.app = q.app := funext (fun i => LinearMap.ext (h i))
  cases p
  cases q
  cases h'
  rfl

theorem actualNativeRotationSection_project31 {A B : BoundedCoh R} (f : A ⟶ B) :
    actualNativeRotationSection31 f ≫ actualNativeRotationProject31 f = 𝟙 (nativeShift31 A 1) := by
  let D := actualNativeRotationCone31 f
  let X := nativeShift31 A 1
  let p : Chain D.cochain X.cochain := actualNativeRotationProject31 f
  let j : Chain X.cochain D.cochain := actualNativeRotationSection31 f
  change Chain.comp p j = Chain.id X.cochain
  apply actualNativeRotation_chain_ext31
  intro i x
  rfl

theorem actualNativeRotationProject_middle31 {A B : BoundedCoh R} (f : A ⟶ B) :
    actualNativeChainConeTargetInclusion31 (actualNativeChainConeTargetInclusion31 f) ≫
      actualNativeRotationProject31 f = actualNativeChainConeSourceProjection31 f := by
  let C := chainCone31 f
  let D := actualNativeRotationCone31 f
  let X := nativeShift31 A 1
  let j : Chain C.cochain D.cochain :=
    actualNativeChainConeTargetInclusion31 (actualNativeChainConeTargetInclusion31 f)
  let p : Chain D.cochain X.cochain := actualNativeRotationProject31 f
  let q : Chain C.cochain X.cochain := actualNativeChainConeSourceProjection31 f
  change Chain.comp p j = q
  apply actualNativeRotation_chain_ext31
  intro i x
  rcases x with ⟨_,_⟩
  rfl

open SYStalk.StalkBounded in
theorem literalStalkConeRotationSection_signedSource21 {M N : Coh R}
    (g : M.M →ₗ[R] N.M) :
    let f : object M ⟶ object N := SYStalk.StalkComplex.morphism (M:=M) (N:=N) g
    actualNativeRotationSection31 f ≫
      actualNativeChainConeSourceProjection31 (actualNativeChainConeTargetInclusion31 f) =
        (nativeShiftBoundedFunctor31 R 1).map f ≫ (literalStalkShiftOneNegIso21 N).hom := by
  let f : object M ⟶ object N := SYStalk.StalkComplex.morphism (M:=M) (N:=N) g
  let D := actualNativeRotationCone31 f
  let X := nativeShift31 (object M) 1
  let Y := nativeShift31 (object N) 1
  let j : Chain X.cochain D.cochain := actualNativeRotationSection31 f
  let p : Chain D.cochain Y.cochain :=
    actualNativeChainConeSourceProjection31 (actualNativeChainConeTargetInclusion31 f)
  let h : Chain X.cochain Y.cochain := (nativeShiftBoundedFunctor31 R 1).map f
  let n : Chain Y.cochain Y.cochain := (literalStalkShiftOneNegIso21 N).hom
  change Chain.comp p j = Chain.comp n h
  apply actualNativeRotation_chain_ext31
  intro i x
  rfl

#print axioms actualNativeRotationProject31
#print axioms actualNativeRotationSection31
#print axioms actualNativeRotationSection_project31
#print axioms actualNativeRotationProject_middle31
#print axioms literalStalkConeRotationSection_signedSource21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
