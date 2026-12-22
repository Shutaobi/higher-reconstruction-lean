import HigherReconstruction.DiagonalBRTVNativeChainConeShiftIso31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVLiteralStalkShiftOneSignNormalization21

/-! For the same ordinary stalk arrow, the fixed cone/shift isomorphism
preserves the target slot and negates the source slot. Therefore it
intertwines the two literal positive projections with the existing
signed source involution, not with the identity. No localization or
geometric distinguishedness is needed for this native equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open CategoryTheory BoundedCoh DiagonalTower
universe u
variable {R : Type u} [CommRing R] {A B : Coh R}

private theorem coneShiftOneSource_chain_ext21 {X Y : Cochain.{u,u} R}
    {p q : Chain X Y} (h : ∀ i x, p.app i x = q.app i x) : p = q := by
  have e : p.app = q.app := funext (fun i => LinearMap.ext (h i))
  cases p
  cases q
  cases e
  rfl

theorem literalStalkCone_shiftOnePositiveSource21 (g : A.M →ₗ[R] B.M) :
    let f : object A ⟶ object B := SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
    let S : BoundedCoh R ⥤ BoundedCoh R := nativeShiftBoundedFunctor31 R 1
    let C := ordinaryStalkCone31 (M:=A) (N:=B) g
    let κ : chainCone31 (S.map f) ⟶ S.obj C := (actualNativeChainConeShiftIso31 f 1).hom
    κ ≫ S.map (ordinaryStalkConePositiveSourceProjection21 (A:=A) (B:=B) g) =
      actualNativeChainConeSourceProjection31 (S.map f) ≫ S.map (literalStalkShiftOneNegIso21 A).hom := by
  let f : object A ⟶ object B := SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
  let S : BoundedCoh R ⥤ BoundedCoh R := nativeShiftBoundedFunctor31 R 1
  let C := ordinaryStalkCone31 (M:=A) (N:=B) g
  let D : BoundedCoh R := chainCone31 (S.map f)
  let X : BoundedCoh R := nativeShift31 (object A) 1
  let κ : Chain D.cochain (S.obj C).cochain := (actualNativeChainConeShiftIso31 f 1).hom
  let sp : Chain (S.obj C).cochain (S.obj X).cochain :=
    S.map (ordinaryStalkConePositiveSourceProjection21 (A:=A) (B:=B) g)
  let p' : Chain D.cochain (S.obj X).cochain := actualNativeChainConeSourceProjection31 (S.map f)
  let sn : Chain (S.obj X).cochain (S.obj X).cochain := S.map (literalStalkShiftOneNegIso21 A).hom
  change Chain.comp sp κ = Chain.comp sn p'
  apply coneShiftOneSource_chain_ext21
  intro i z
  change (object B).cochain.X (i+1) × (object A).cochain.X ((i+1)+1) at z
  rcases z with ⟨b,a⟩
  have hκ : κ.app i (b,a) =
      (b, degreeSign R (1 : ℤ) • castComponent (object A) (actualNativeConeShiftIndex31 i 1).symm a) :=
    actualNativeChainConeShiftIso_hom_app31 f 1 i b a
  have hCast : castComponent (object A) (actualNativeConeShiftIndex31 i 1).symm a = a :=
    actualNativeConeShift_cast_loop31 (object A) (actualNativeConeShiftIndex31 i 1).symm a
  have hSign : degreeSign R (1 : ℤ) = -1 := by simp [degreeSign]
  change (κ.app i (b,a)).2 = -a
  rw [hκ, hCast, hSign, neg_smul, one_smul]

#print axioms literalStalkCone_shiftOnePositiveSource21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
