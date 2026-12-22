import HigherReconstruction.DiagonalBRTVLiteralFixedThirdDirectProjectionTheta21
import HigherReconstruction.DiagonalBRTVLiteralFixedRowsTopSignedQuotientPositiveTheta21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowPositiveThetaNatural21

/-! Paste only the right arrow for the supplied fixed third point.
Pass the one u₀, α and m of 8304 together with their original top and
quotient equations. No second comparison, shifted W or geometric
distinguished triangle is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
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
local notation "J" => s.literalShiftFreeCoh31 Q.down
local notation "S" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem literalFixedThird_actualThetaPositiveConnector21 [Module.Projective R J'.M]
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (u₀ : (J).M →ₗ[R] J'.M)
    (hᵢ : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x)
    (α : (S).M →ₗ[R] S'.M)
    (hₚ : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z))
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hp : bot.p.comp m = α.comp (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let G := (Th)
    let ma : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
    let pw : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let pz : object Z ⟶ object S := SYStalk.StalkComplex.morphism (M:=Z) (N:=S)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))
    let d := literalFixedStableRowsActualThetaIsoPair21 s (Q:=Q) (T:=T) J' W S' top bot g b' hl hr
    let c := literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff
    G.map ma ≫ G.map pw ≫ d.2.hom = G.map pz ≫ c.hom := by
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let ma : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
  let pw : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
  let pz : object Z ⟶ object S := SYStalk.StalkComplex.morphism (M:=Z) (N:=S)
    (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))
  let aq : object S ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
  let d := literalFixedStableRowsActualThetaIsoPair21 s (Q:=Q) (T:=T) J' W S' top bot g b' hl hr
  let c := literalSignedShiftRowPositiveThetaSuspensionIso21 s Q aAff
  have hproj : (Th).map ma ≫ (Th).map pw = (Th).map pz ≫ (Th).map aq :=
    literalFixedThird_directProjection_actualTheta21 s a W S' bot α m hp
  have htop : (Th).map aq ≫ d.2.hom = c.hom :=
    literalFixedRows_topSignedQuotient_positiveTheta21 s (Q:=Q) (T:=T)
      aAff J' W S' top bot g b' hl hr u₀ hᵢ α hₚ
  calc
    _ = ((Th).map ma ≫ (Th).map pw) ≫ d.2.hom := (Category.assoc _ _ _).symm
    _ = ((Th).map pz ≫ (Th).map aq) ≫ d.2.hom :=
      congrArg (fun v : (Th).obj (object Z) ⟶ (Th).obj (object S') => v ≫ d.2.hom) hproj
    _ = (Th).map pz ≫ ((Th).map aq ≫ d.2.hom) := Category.assoc _ _ _
    _ = _ := congrArg
      (fun v : (Th).obj (object S) ⟶ (Th).obj (nativeShift31 (object (s.entryCok Q.down)) 1) =>
        (Th).map pz ≫ v) htop

#print axioms literalFixedThird_actualThetaPositiveConnector21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
