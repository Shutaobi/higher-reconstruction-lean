import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVLiteralShiftMiddleProjective21
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! The precise first arrow of the fixed W diagram can differ
ordinarily from Coker(a). Its actual Θ value agrees by the very same
factor through the literal signed free middle returned in 8304. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))
local notation "HeadSourceCoh" => s.entryCok Q.down
local notation "HeadTargetCoh" => s.entryCok T.down
local notation "J" => s.literalShiftFreeCoh31 Q.down

omit [Fintype I] in
theorem literalFixedStableHead_actualTheta_eq21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (g : (HeadSourceCoh).M →ₗ[R] (HeadTargetCoh).M) (d : (J).M →ₗ[R] (HeadTargetCoh).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down)) :
    let G := (Th)
    let f : object HeadSourceCoh ⟶ object HeadTargetCoh := SYStalk.StalkComplex.morphism (M:=HeadSourceCoh) (N:=HeadTargetCoh) g
    let fₐ : object HeadSourceCoh ⟶ object HeadTargetCoh := SYStalk.StalkComplex.morphism (M:=HeadSourceCoh) (N:=HeadTargetCoh)
      (s.onLiteralClosedCoker31 a)
    G.map f = G.map fₐ := by
  letI : Module.Projective R (J).M := literalShiftFreeCoh_projective21 s Q.down
  let c : (HeadSourceCoh).M →ₗ[R] (HeadTargetCoh).M := s.onLiteralClosedCoker31 a
  let j : (HeadSourceCoh).M →ₗ[R] (J).M := literalShiftInclR31 s Q.down
  let p := (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=HeadSourceCoh) (N:=HeadTargetCoh)
  have hz : p (d.comp j) = 0 :=
    actualSYReference_factorProjective_zero31 k (A:=HeadSourceCoh) (B:=HeadTargetCoh) (P:=J) j d
  have he : p g = p c := by
    apply sub_eq_zero.mp
    rw [← map_sub, hd]
    exact hz
  calc
    _ = p g := (actualSYReferenceSingularity_fromMap31 k (A:=HeadSourceCoh) (B:=HeadTargetCoh) g).symm
    _ = p c := he
    _ = _ := actualSYReferenceSingularity_fromMap31 k (A:=HeadSourceCoh) (B:=HeadTargetCoh) c

#print axioms literalFixedStableHead_actualTheta_eq21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
