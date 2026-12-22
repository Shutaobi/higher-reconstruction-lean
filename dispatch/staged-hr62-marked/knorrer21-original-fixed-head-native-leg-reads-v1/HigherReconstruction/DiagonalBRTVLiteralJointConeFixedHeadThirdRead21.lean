import HigherReconstruction.DiagonalBRTVLiteralJointConeFixedHeadMiddleMap21

/-! Read the supplied third representative on the exact pull of the two
joint cones: it is the given m on the two actual summands. No assertion
that all possible ordinary m have these reads and no new choice of m. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J J' Z W S S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J.M S.M)
variable (top' : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M Z.M S.M)
variable (bot' : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable (b : J.M →ₗ[R] Z.M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b (top.i x)) (hr : ∀ z, bot.p (b z) = top.p z)
variable (hl' : ∀ x, bot'.i (g x) = b' (top'.i x)) (hr' : ∀ z, bot'.p (b' z) = top'.p z)
variable (v : J.M →ₗ[R] J'.M) (hv : ∀ x, v (top.i x) = top'.i x)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem literalFixedHeadThirdChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalJointConeFixedHeadMiddleMap_thirdRead21
    (m : Z.M →ₗ[R] W.M) (hi : ∀ y, m (bot.i y) = bot'.i y)
    (hb : ∀ z, m (b z) = b' (v z)) :
    literalJointConeFixedHeadMiddleMap21 s J J' S S' top top' g v hv ≫
        literalFixedStableRowsJointToW21 s J' W S' top' bot' g b' hl' hr' =
      literalFixedStableRowsJointToW21 s J Z S top bot g b hl hr ≫
        (show object Z ⟶ object W from SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m) := by
  let E : BoundedCoh R := literalJointRelationStalkCone21 s J S top g
  let E' : BoundedCoh R := literalJointRelationStalkCone21 s J' S' top' g
  let K : Chain E.cochain E'.cochain :=
    literalJointConeFixedHeadMiddleMap21 s J J' S S' top top' g v hv
  let π : Chain E.cochain (object Z).cochain :=
    literalFixedStableRowsJointToW21 s J Z S top bot g b hl hr
  let π' : Chain E'.cochain (object W).cochain :=
    literalFixedStableRowsJointToW21 s J' W S' top' bot' g b' hl' hr'
  let μ : Chain (object Z).cochain (object W).cochain :=
    SYStalk.StalkComplex.morphism (M:=Z) (N:=W) m
  change Chain.comp π' K = Chain.comp μ π
  apply literalFixedHeadThirdChain_ext21
  intro n x
  by_cases hn : n = 0
  · subst n
    rcases x with ⟨⟨y,z⟩,a⟩
    change bot'.i y + b' (v z) = m (bot.i y + b z)
    rw [map_add m, hi y, hb z]
  · exact @Subsingleton.elim ((object W).cochain.X n)
      (SYStalk.StalkComplex.nonzero_degree_trivial W n hn) _ _

#print axioms literalJointConeFixedHeadMiddleMap_thirdRead21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
