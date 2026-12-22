import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCycle21
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.FASequence

/-! Apply the actual bounded Θ to the positive projection equation
 of the very same ordinary joint comparison. Retain the two distinct
 original quotients and both exact stalk maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
open DiagonalTower (Chain Cochain)

universe u
variable {R : Type u} [CommRing R]

private abbrev fixedThirdOrdinaryStalkMap21 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    object M ⟶ object N :=
  SYStalk.StalkComplex.morphism (M:=M) (N:=N) f

private theorem fixedThirdOrdinaryStalkChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

private theorem fixedThirdOrdinaryStalkMap_comp21 {M N U : Coh R}
    (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] U.M) :
    fixedThirdOrdinaryStalkMap21 (M:=M) (N:=N) f ≫ fixedThirdOrdinaryStalkMap21 (M:=N) (N:=U) g =
      fixedThirdOrdinaryStalkMap21 (M:=M) (N:=U) (g.comp f) := by
  let a : Chain (object M).cochain (object N).cochain := fixedThirdOrdinaryStalkMap21 (M:=M) (N:=N) f
  let b : Chain (object N).cochain (object U).cochain := fixedThirdOrdinaryStalkMap21 (M:=N) (N:=U) g
  let c : Chain (object M).cochain (object U).cochain := fixedThirdOrdinaryStalkMap21 (M:=M) (N:=U) (g.comp f)
  change Chain.comp b a = c
  apply fixedThirdOrdinaryStalkChain_ext21
  intro n x
  by_cases hn : n = 0
  · subst n
    rfl
  · exact @Subsingleton.elim ((object U).cochain.X n)
      (SYStalk.StalkComplex.nonzero_degree_trivial U n hn) _ _

variable {k I : Type u} [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
local notation "S" => s.entryCok (Factor.literalSuspendFactor31 Q.down)
local notation "Th" => (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R))

theorem literalFixedThird_directProjection_actualTheta21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) (W S' : Coh R)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (α : (S).M →ₗ[R] S'.M) (m : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M →ₗ[R] W.M)
    (hp : bot.p.comp m = α.comp (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))) :
    let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
    let G := (Th)
    let ma : object Z ⟶ object W := SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
    let pw : object W ⟶ object S' := SYStalk.StalkComplex.morphism (M:=W) (N:=S') bot.p
    let pz : object Z ⟶ object S := SYStalk.StalkComplex.morphism (M:=Z) (N:=S)
      (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))
    let aq : object S ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
    G.map ma ≫ G.map pw = G.map pz ≫ G.map aq := by
  let Z := s.entryCok (literalStandardConeOfClosed21 φ₀ a).down
  let p : Z.M →ₗ[R] (S).M := s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
  let ma : object Z ⟶ object W := fixedThirdOrdinaryStalkMap21 (M:=Z) (N:=W) m
  let pw : object W ⟶ object S' := fixedThirdOrdinaryStalkMap21 (M:=W) (N:=S') bot.p
  let pz : object Z ⟶ object S := fixedThirdOrdinaryStalkMap21 (M:=Z) (N:=S) p
  let aq : object S ⟶ object S' := fixedThirdOrdinaryStalkMap21 (M:=S) (N:=S') α
  have h : ma ≫ pw = pz ≫ aq :=
    (fixedThirdOrdinaryStalkMap_comp21 (M:=Z) (N:=W) (U:=S') m bot.p).trans
      ((congrArg (fun g : Z.M →ₗ[R] S'.M => fixedThirdOrdinaryStalkMap21 (M:=Z) (N:=S') g) hp).trans
        (fixedThirdOrdinaryStalkMap_comp21 (M:=Z) (N:=S) (U:=S') p α).symm)
  calc
    _ = (Th).map (ma ≫ pw) := (Functor.map_comp (Th) ma pw).symm
    _ = (Th).map (pz ≫ aq) := congrArg (fun g : object Z ⟶ object S' => (Th).map g) h
    _ = _ := Functor.map_comp (Th) pz aq

#print axioms literalFixedThird_directProjection_actualTheta21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
