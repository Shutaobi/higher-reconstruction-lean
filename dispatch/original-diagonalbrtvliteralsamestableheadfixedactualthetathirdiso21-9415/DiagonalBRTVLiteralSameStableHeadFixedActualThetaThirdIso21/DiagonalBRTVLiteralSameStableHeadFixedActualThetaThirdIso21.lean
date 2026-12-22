import HigherReconstruction.DiagonalBRTVLiteralSameStableHeadQPerfReadsRepresentatives21
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31

/-! Read the already checked adjusted same-g third-point iso in the
 actual Θ category. Its ordinary representative is exactly the given
 m of the 8304 packet, not a chosen isomorphism replacing that arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F} (aAff : Affine F)
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
local notation "φ₀" => (algebraMap k (P k I))
local notation "FreeCoh" => s.literalShiftFreeCoh31 Q.down
local notation "QuotCoh" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "Lq" => (qAc R ⋙ qPerf31 R)
local notation "Fr" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

def literalSameStableHeadFixedActualThetaThirdIso21 [Module.Projective R J'.M]
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (d : (FreeCoh).M →ₗ[R] (s.entryCok T.down).M)
    (hd : g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down))
    (u₀ : (FreeCoh).M →ₗ[R] J'.M)
    (hu : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y)
    (hmb : ∀ z, m (literalStandardClosedCokerBottomR21 s a z) = b' (u₀ z) - bot.i (d z))
    (α : (QuotCoh).M →ₗ[R] S'.M)
    (hα : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z)) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
    {b : (Th).obj (object Z) ≅ (Th).obj (object W) // b.hom = (Th).map μ} := by
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let μ : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
  let e := literalSameStableHeadFixedQPerfComparison21 s (Q:=Q) (T:=T)
    J' W S' top bot g b' hl hr a aAff d hd
  let b : (Lq).obj (object Z) ≅ (Lq).obj (object W) := e.1.1
  have hb : b.hom = (Lq).map μ :=
    (literalSameStableHeadFixedQPerf_readsRepresentatives21 s (Q:=Q) (T:=T)
      J' W S' top bot g b' hl hr a aAff d hd u₀ hu m hmi hmb α hα).1
  let η : Lq ⋙ Fr ≅ Th := eqToIso (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))
  refine ⟨((η.app (object Z)).symm ≪≫ (Fr).mapIso b) ≪≫ η.app (object W), ?_⟩
  change (((η.app (object Z)).inv ≫ (Fr).map b.hom) ≫ (η.app (object W)).hom) = (Th).map μ
  rw [hb]
  have hη : (Lq ⋙ Fr).map μ ≫ (η.app (object W)).hom =
      (η.app (object Z)).hom ≫ (Th).map μ := η.hom.naturality μ
  calc
    _ = (η.app (object Z)).inv ≫ ((Lq ⋙ Fr).map μ ≫ (η.app (object W)).hom) :=
      Category.assoc _ _ _
    _ = (η.app (object Z)).inv ≫ ((η.app (object Z)).hom ≫ (Th).map μ) :=
      congrArg (fun r : (Lq ⋙ Fr).obj (object Z) ⟶ (Th).obj (object W) =>
        (η.app (object Z)).inv ≫ r) hη
    _ = _ := by rw [← Category.assoc, (η.app (object Z)).inv_hom_id, Category.id_comp]

#print axioms literalSameStableHeadFixedActualThetaThirdIso21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
