import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31
import HigherReconstruction.DiagonalBRTVSelectedKoszulSecond31

/-! A natural identification on the original coherent-modules projection
forces the exact selected PV comparison, not merely objectwise matches.
The required target realization is explicit and not fabricated here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open CategoryTheory BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (S : Singularity k R)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 200000

def originalCohToKoszulSecond31 : OriginalCohCat31 R ⥤ nativeKoszulSecondDerived31 s :=
  OriginalCohCat31.stalkFunctor31 R ⋙ qAc R ⋙ qPerf31 R ⋙ nativeKoszulAfterPerf31 s

variable (G : nativeKoszulSecondDerived31 s ⥤ OriginalTableHZero31 S.model)
variable (η : originalCohToKoszulSecond31 s ⋙ G ≅ OriginalCohCat31.projectionFunctor31 S)

theorem originalProjectionKoszul_read31 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    η.inv.app (⟨M⟩ : OriginalCohCat31 R) ≫
      G.map ((nativeKoszulAfterPerf31 s).map ((qPerf31 R).map ((qAc R).map
        (SYStalk.StalkComplex.morphism (M:=M) (N:=N) f)))) ≫
      η.hom.app (⟨N⟩ : OriginalCohCat31 R) = S.coh.fromMap (M:=M) (N:=N) f := by
  let M' : OriginalCohCat31 R := ⟨M⟩
  let N' : OriginalCohCat31 R := ⟨N⟩
  let f' : M' ⟶ N' := f
  let P₁ := originalCohToKoszulSecond31 s ⋙ G
  let P₂ := OriginalCohCat31.projectionFunctor31 S
  have h : P₁.map f' ≫ η.hom.app N' = η.hom.app M' ≫ P₂.map f' :=
    η.hom.naturality f'
  have unit : η.inv.app M' ≫ η.hom.app M' = 𝟙 (P₂.obj M') :=
    congrArg (fun n : P₂ ⟶ P₂ => n.app M') η.inv_hom_id
  change η.inv.app M' ≫ P₁.map f' ≫ η.hom.app N' = P₂.map f'
  rw [h,← CategoryTheory.Category.assoc,unit,CategoryTheory.Category.id_comp]

section Selected
variable [Fintype I] [IsLocalRing R] {b : I → P k I}
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

theorem originalProjectionKoszul_selected31 (a : Affine F) :
    η.inv.app (⟨s.cokernel (point hb)⟩ : OriginalCohCat31 R) ≫
      G.map ((qKoszulPerf31 s).map (selectedKoszulFoldQIso31 s hb a).hom ≫
        (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (selectedKoszulEntryStrict31 s h hb))) ≫
      η.hom.app (⟨Coh.residue R⟩ : OriginalCohCat31 R) =
        S.coh.fromMap (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb) := by
  rw [← selectedKoszulAfterPerf31 s h hb a]
  exact originalProjectionKoszul_read31 s S G η (s.comparison h hb)

end Selected
#print axioms originalCohToKoszulSecond31
#print axioms originalProjectionKoszul_read31
#print axioms originalProjectionKoszul_selected31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
