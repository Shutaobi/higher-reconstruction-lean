import Mathlib.CategoryTheory.Whiskering
import HigherReconstruction.DiagonalBRTVNativeQPerfShiftOne31
import HigherReconstruction.DiagonalBRTVLiteralStalkShiftOneSignNormalization21

/-! The sign change needed to compare the native positive cone
projection with the Stacks negative projection is a natural
automorphism of the actual bounded shift. After the original two
localizations, the corresponding last-arrow comparisons agree.
This does not install distinguished triangles. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)
universe u
variable {R : Type u} [CommRing R]
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem nativeVerdierSign_chain_ext31 {C D : Cochain.{u,u} R}
    {f g : Chain C D} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

private def actualNativeBoundedNegativeIdentityIso31 (C : BoundedCoh R) : C ≅ C := by
  let n : Chain C.cochain C.cochain := {
    app i := -(LinearMap.id : C.cochain.X i →ₗ[R] C.cochain.X i)
    comm i x := by
      change C.cochain.d i (-x) = -(C.cochain.d i x)
      exact map_neg _ _ }
  have h : Chain.comp n n = Chain.id C.cochain := by
    apply nativeVerdierSign_chain_ext31
    intro i x
    change -(-x) = x
    exact neg_neg x
  exact { hom := n, inv := n, hom_inv_id := h, inv_hom_id := h }

def actualNativeBoundedShiftOneNegativeNatIso31 (R : Type u) [CommRing R] :
    nativeShiftBoundedFunctor31 R 1 ≅ nativeShiftBoundedFunctor31 R 1 :=
  NatIso.ofComponents (fun C => actualNativeBoundedNegativeIdentityIso31 ((nativeShiftBoundedFunctor31 R 1).obj C))
    (by
      intro X Y f
      let z : Chain (nativeShift31 X 1).cochain (nativeShift31 Y 1).cochain :=
        (nativeShiftBoundedFunctor31 R 1).map f
      apply nativeVerdierSign_chain_ext31
      intro i x
      change -(z.app i x) = z.app i (-x)
      exact (map_neg (z.app i) x).symm)

theorem actualNativeBoundedShiftOneNegativeNatIso_stalkInv31 (A : Coh R) :
    (actualNativeBoundedShiftOneNegativeNatIso31 R).inv.app (object A) =
      (literalStalkShiftOneNegIso21 A).hom := by
  apply nativeVerdierSign_chain_ext31
  intro i x
  rfl

def actualNativeDoubleQuotientShiftOneNegativeFacIso31 (R : Type u) [CommRing R] :
    (qAc R ⋙ qPerf31 R) ⋙ actualNativeQPerfShiftOne31 R ≅
      nativeShiftBoundedFunctor31 R 1 ⋙ (qAc R ⋙ qPerf31 R) :=
  actualNativeDoubleQuotientShiftOneFacIso31 R ≪≫
    isoWhiskerRight (actualNativeBoundedShiftOneNegativeNatIso31 R) (qAc R ⋙ qPerf31 R)

theorem literalStalkCone_positiveProjection_StacksShiftComparison31 {A B : Coh R}
    (g : A.M →ₗ[R] B.M) :
    let L := qAc R ⋙ qPerf31 R
    L.map (ordinaryStalkConePositiveSourceProjection21 g) ≫
      (actualNativeDoubleQuotientShiftOneNegativeFacIso31 R).inv.app (object A) =
    L.map (ordinaryStalkConeNegativeSourceProjection21 g) ≫
      (actualNativeDoubleQuotientShiftOneFacIso31 R).inv.app (object A) := by
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let C := ordinaryStalkCone31 g
  let X := nativeShift31 (object A) 1
  let P : C ⟶ X := ordinaryStalkConePositiveSourceProjection21 g
  let N : C ⟶ X := ordinaryStalkConeNegativeSourceProjection21 g
  let ν : X ⟶ X := (literalStalkShiftOneNegIso21 A).hom
  let e := (actualNativeDoubleQuotientShiftOneFacIso31 R).inv.app (object A)
  let e' := (actualNativeDoubleQuotientShiftOneNegativeFacIso31 R).inv.app (object A)
  have h : e' = L.map ν ≫ e := by
    calc
      e' = L.map ((actualNativeBoundedShiftOneNegativeNatIso31 R).inv.app (object A)) ≫ e := rfl
      _ = L.map ν ≫ e :=
        congrArg (fun f : X ⟶ X => L.map f ≫ e)
          (actualNativeBoundedShiftOneNegativeNatIso_stalkInv31 A)
  change L.map P ≫ e' = L.map N ≫ e
  calc
    _ = L.map P ≫ L.map ν ≫ e := congrArg (fun f => L.map P ≫ f) h
    _ = (L.map P ≫ L.map ν) ≫ e := (Category.assoc _ _ _).symm
    _ = L.map (P ≫ ν) ≫ e := congrArg (fun f => f ≫ e) (L.map_comp P ν).symm
    _ = _ := congrArg (fun f : C ⟶ X => L.map f ≫ e) (ordinaryStalkCone_posSource_signRead21 g)

#print axioms actualNativeBoundedShiftOneNegativeNatIso31
#print axioms actualNativeBoundedShiftOneNegativeNatIso_stalkInv31
#print axioms literalStalkCone_positiveProjection_StacksShiftComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
