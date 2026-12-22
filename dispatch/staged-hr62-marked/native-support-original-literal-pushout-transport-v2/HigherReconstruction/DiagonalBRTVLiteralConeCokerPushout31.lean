import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushoutBlock31

/-! The same original P-Coker linear pushout, transported from its
actual signed block quotient by the already checked Coker conjugacy.
This is only the arbitrary-target linear extension and uniqueness;
no categorical assembly, R restriction, or geometric triangle is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)
variable {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
variable {M : Type u} [AddCommGroup M] [Module A M]
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeCoker_isPushout31
    (u : T.cok →ₗ[A] M) (v : literalShiftFree31 Q →ₗ[A] M)
    (sq : ∀ x, u (literalConeSourceCokerMap31 Q T h hg x) = v (literalShiftIncl31 Q x)) :
    ∃! w, BlockCoker31.linearPairExtensions31
      (literalConeCokerIncl31 Q T h hg) (literalConeCokerBottom31 Q T h hg) u v w := by
  let e := literalConeCokerEquiv31 Q T h hg
  let i := literalConeCokerIncl31 Q T h hg
  let j := literalConeCokerBottom31 Q T h hg
  have hi : e.toLinearMap.comp i = BlockCoker31.incl31 T.d₁ (-Q.d₀)
      (literalEvenMatrixPart31 Q T g h 0) :=
    LinearMap.ext (literalConeCokerIncl_equivRead31 Q T h hg)
  apply BlockCoker31.linearPairExtensions_pullback31 e i j u v
  rw [hi]
  exact literalConeCoker_isPushoutInBlock31 Q T h hg u v sq

#print axioms literalConeCoker_isPushout31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
