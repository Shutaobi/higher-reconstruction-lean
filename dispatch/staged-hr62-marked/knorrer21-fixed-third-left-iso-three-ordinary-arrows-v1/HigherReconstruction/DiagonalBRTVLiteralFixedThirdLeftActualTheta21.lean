import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerInclusion21
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.FASequence

/-! Read the same left inclusion directly from the actual m i_Z = i_W
 of 8304. Only the original ordinary maps and their actual Θ images
 enter; no equality of the two distinct ordinary first arrows is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
local notation "MiddleCoh" => s.entryCok T.down
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem literalFixedThird_leftActualTheta21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (W S' : Coh R) (bot : Slice R (MiddleCoh).M W.M S'.M)
    (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hmi : ∀ y, m (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let G := (Th)
    let iz : object MiddleCoh ⟶ object Z := SYStalk.StalkComplex.morphism (M:=MiddleCoh) (N:=Z)
      (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i)
    let iw : object MiddleCoh ⟶ object W := SYStalk.StalkComplex.morphism (M:=MiddleCoh) (N:=W) bot.i
    let ma : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
    G.map iz ≫ G.map ma = G.map iw := by
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let i : (MiddleCoh).M →ₗ[R] Z.M := s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i
  let D := actualSYReferenceSingularity31 k (R:=R)
  have h : m.comp i = bot.i := LinearMap.ext hmi
  change D.model.dg.comp (zero_add (0:ℤ)) (D.coh.fromMap (M:=Z) (N:=W) m)
      (D.coh.fromMap (M:=MiddleCoh) (N:=Z) i) = D.coh.fromMap (M:=MiddleCoh) (N:=W) bot.i
  exact (D.coh.mul (M:=MiddleCoh) (N:=Z) (T:=W) i m).symm.trans
    (congrArg (D.coh.fromMap (M:=MiddleCoh) (N:=W)) h)

#print axioms literalFixedThird_leftActualTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
