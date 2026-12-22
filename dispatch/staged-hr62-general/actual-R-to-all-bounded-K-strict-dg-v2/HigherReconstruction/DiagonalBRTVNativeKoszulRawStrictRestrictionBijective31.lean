import HigherReconstruction.DiagonalBRTVNativeKoszulRawStrictRestriction31

/-! On its literal h=0 endpoints, base restriction is an isomorphism
on each graded map carrier, not merely a map on H⁰. The inverse
recovers R-linearity using the same surjective π. This does not
assert that every strict K-module has h=0. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (K : BoundedCoh R → Prop)
set_option maxRecDepth 4700

theorem nativeKoszulRestrictionZeroStrict_degreeBijective31 (A B : BoundedCoh R) (q : ℤ) :
    Function.Bijective (((nativeKoszulRestrictionZeroStrict31 s K).map A B).app q) := by
  constructor
  · intro f g e
    apply ULift.ext
    funext i
    apply LinearMap.ext
    intro x
    exact congrArg (fun z : ((liftTable (actualKoszulCohsTable31 F)).hom
      (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).X q => z.down.val i x) e
  · intro g
    let f : Homogeneous A B q := fun i =>
      recoverNativeMap31 s (M:=A.cochain.X i) (N:=B.cochain.X (target i q)) (g.down.val i)
    refine ⟨ULift.up f,?_⟩
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    rfl

#print axioms nativeKoszulRestrictionZeroStrict_degreeBijective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
