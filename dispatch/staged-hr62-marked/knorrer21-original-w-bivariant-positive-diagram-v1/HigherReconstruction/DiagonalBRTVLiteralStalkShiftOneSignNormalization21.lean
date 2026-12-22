import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeSignedSourceProjection21

/-! Normalize the checked native source sign by an actual involution on
the literal signed stalk shift. The positive projection is the 7025
projection; no localization or change of the ordinary cone is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open CategoryTheory BoundedCoh
open DiagonalTower (Chain Cochain)

universe u
variable {R : Type u} [CommRing R]
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem literalStalkSignChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have hh : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases hh
  rfl

def literalStalkShiftOneNegIso21 (A : Coh R) :
    nativeShift31 (object A) 1 ≅ nativeShift31 (object A) 1 := by
  let X := nativeShift31 (object A) 1
  let n : Chain X.cochain X.cochain := {
    app i := -(LinearMap.id : X.cochain.X i →ₗ[R] X.cochain.X i)
    comm i x := by
      change X.cochain.d i (-x) = -(X.cochain.d i x)
      exact map_neg _ _ }
  have h : Chain.comp n n = Chain.id X.cochain := by
    apply literalStalkSignChain_ext21
    intro i x
    change -(-x) = x
    exact neg_neg x
  exact { hom := n, inv := n, hom_inv_id := h, inv_hom_id := h }

variable {A B : Coh R}

abbrev ordinaryStalkConePositiveSourceProjection21 (f : A.M →ₗ[R] B.M) :
    ordinaryStalkCone31 f ⟶ nativeShift31 (object A) 1 :=
  actualNativeChainConeSourceProjection31
    (show object A ⟶ object B from SYStalk.StalkComplex.morphism (M:=A) (N:=B) f)

theorem ordinaryStalkCone_negSource_signNormalize21 (f : A.M →ₗ[R] B.M) :
    ordinaryStalkConeNegativeSourceProjection21 f ≫ (literalStalkShiftOneNegIso21 A).hom =
      ordinaryStalkConePositiveSourceProjection21 f := by
  let C := ordinaryStalkCone31 f
  let X := nativeShift31 (object A) 1
  let minus : Chain C.cochain X.cochain := ordinaryStalkConeNegativeSourceProjection21 f
  let n : Chain X.cochain X.cochain := (literalStalkShiftOneNegIso21 A).hom
  let plus : Chain C.cochain X.cochain := ordinaryStalkConePositiveSourceProjection21 f
  change Chain.comp n minus = plus
  apply literalStalkSignChain_ext21
  intro i z
  rcases z with ⟨_,x⟩
  change -(-x) = x
  exact neg_neg x

theorem ordinaryStalkCone_posSource_signRead21 (f : A.M →ₗ[R] B.M) :
    ordinaryStalkConePositiveSourceProjection21 f ≫ (literalStalkShiftOneNegIso21 A).hom =
      ordinaryStalkConeNegativeSourceProjection21 f := by
  let C := ordinaryStalkCone31 f
  let X := nativeShift31 (object A) 1
  let minus : Chain C.cochain X.cochain := ordinaryStalkConeNegativeSourceProjection21 f
  let n : Chain X.cochain X.cochain := (literalStalkShiftOneNegIso21 A).hom
  let plus : Chain C.cochain X.cochain := ordinaryStalkConePositiveSourceProjection21 f
  change Chain.comp n plus = minus
  apply literalStalkSignChain_ext21
  intro i z
  rcases z with ⟨_,x⟩
  rfl

#print axioms literalStalkShiftOneNegIso21
#print axioms ordinaryStalkConePositiveSourceProjection21
#print axioms ordinaryStalkCone_negSource_signNormalize21
#print axioms ordinaryStalkCone_posSource_signRead21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
