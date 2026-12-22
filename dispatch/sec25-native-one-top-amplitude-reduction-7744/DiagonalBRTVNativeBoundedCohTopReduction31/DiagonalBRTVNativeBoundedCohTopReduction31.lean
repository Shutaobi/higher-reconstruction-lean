import HigherReconstruction.DiagonalBRTVNativeTopFreeCoverConeRows31
import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusionPerfect31
import HigherReconstruction.DiagonalBRTVNativeGoodUpperCutTopQuasi31

/-! One amplitude reduction in the original second quotient. Form the
finite free cover of the actual top term, take its original cone, then
apply the honest good upper cutoff at one lower. The lower vanishing
bound is unchanged. The conclusion is neither MCM coverage nor
replacement of the ordinary localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem actualNativeBoundedCoh_topReduction31 (B : BoundedCoh R) {l a : ℤ} (hla : l ≤ a)
    (hlo : ∀ i : ℤ, i < l → Subsingleton (B.cochain.X i))
    (hgt : ∀ i : ℤ, a+1 < i → Subsingleton (B.cochain.X i)) :
    ∃ C : BoundedCoh R,
      (∀ i : ℤ, i < l → Subsingleton (C.cochain.X i)) ∧
      (∀ i : ℤ, a < i → Subsingleton (C.cochain.X i)) ∧
      Nonempty ((qPerf31 R).obj ((qAc R).obj B) ≅ (qPerf31 R).obj ((qAc R).obj C)) := by
  letI : Module.Finite R (B.cochain.X (a+1)) := B.finiteTerm (a+1)
  obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' R (B.cochain.X (a+1))
  let f := actualNativeTopFreeStalkMap31 B (a+1) p hgt
  let D := actualNativeTopFreeCoverCone31 B a p hgt
  let C := actualNativeGoodUpperBounded31 D ((a+1)-1)
  have hDabove := actualNativeTopFreeCoverCone_above31 B a p hgt
  have hDincoming : Function.Surjective (D.cochain.d ((a+1)-1)) := by
    rw [show (a+1)-1 = a by omega]
    exact actualNativeTopFreeCoverCone_incoming_onto31 B a p hgt hp
  have hCbelow (i : ℤ) (hi : i < l) : Subsingleton (C.cochain.X i) := by
    letI : Subsingleton (D.cochain.X i) := actualNativeTopFreeCoverCone_below31 B a p hgt hla hlo i hi
    exact ⟨fun x y => Subtype.ext (Subsingleton.elim x.val y.val)⟩
  have hCabove (i : ℤ) (hi : a < i) : Subsingleton (C.cochain.X i) :=
    nativeGoodUpperCochain_above31 D.cochain (show (a+1)-1 < i by omega)
  let g : B ⟶ D := actualNativeChainConeTargetInclusion31 f
  letI : IsIso ((qPerf31 R).map ((qAc R).map g)) :=
    actualNativeChainConeTargetInclusion_qPerfIso31 f (actualNativeTopFreeStalk_projective31 m (a+1))
  let e : (qAc R).obj C ≅ (qAc R).obj D :=
    actualNativeGoodUpperCutTopQAcIso31 D (a+1) hDabove hDincoming
  exact ⟨C, hCbelow, hCabove,
    ⟨asIso ((qPerf31 R).map ((qAc R).map g)) ≪≫ ((qPerf31 R).mapIso e).symm⟩⟩

#print axioms actualNativeBoundedCoh_topReduction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
