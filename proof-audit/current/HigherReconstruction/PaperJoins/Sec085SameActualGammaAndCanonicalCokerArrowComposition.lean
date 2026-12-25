import HigherReconstruction.PaperJoins.Sec085ActualQuartetOrlovOnRawClosedArrows
import HigherReconstruction.KNNatural

/- Two natural functors choose the SAME actual finite module at the
   middle of the route. Only the singularity-world comparison on
   ordinary module maps is a model-realization datum. The closed MF
   arrows on the second leg are proved by the constructed quartet. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita PointRecovery
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights Characteristic.Upper
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open SYStalk.OmegaCup31 Assemble
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 2000000
variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I}
variable (Y : Cat.World.{0,1} k)
variable (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)
variable (image : ExactImage R Y.G Γ)
variable (inc : Y.enhancement.dg.Embedding (actualSYReferenceSingularity31 k (R:=R)).model.dg)

def actualFiniteZeroClass85 {N T : BRTV.Coh R} (f : N.M →ₗ[R] T.M) :
    (⟨Γ N.M⟩ : Table.OriginalHZeroObj31 Y.enhancement.dg) ⟶ ⟨Γ T.M⟩ :=
  (Y.B.zeroClass _ _).symm ⟨image.map f,image.grade f⟩

/-- A single coherent isomorphism for all actual finite modules and
   their R-linear maps.  It mentions neither matrix factorizations,
   Orlov, Booth, the two physical parameters nor the orbit conclusion. -/
structure ActualGammaStalkNaturalSelection85 where
  app : ∀ N : BRTV.Coh R, (⟨inc.obj (Γ N.M)⟩ :
    Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg) ≅
      ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule N⟩
  map : ∀ (N T : BRTV.Coh R) (f : N.M →ₗ[R] T.M),
    inc.originalHZeroFunctor31.map (actualFiniteZeroClass85 Y Γ image (N:=N) (T:=T) f) ≫
      (app T).hom = (app N).hom ≫
        (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=N) (N:=T) f

variable (aΓ : ActualGammaStalkNaturalSelection85 Y Γ image inc)

def ActualGammaStalkNaturalSelection85.agree (N : BRTV.Coh R) :
    Nonempty ((actualSYReferenceSingularity31 k (R:=R)).model.dg.Match (inc.obj (Γ N.M))
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N)) :=
  ⟨Table.match_of_originalHZeroIso31 _ (aΓ.app N)⟩

private theorem actualIdentityLegArrow85 {S : Morita.Category.{0,0,1} k} {x y : S.Obj}
    (f : (⟨x⟩ : Table.OriginalHZeroObj31 S.dg) ⟶ ⟨y⟩) :
    (Route.identityLeg S).originalHZeroEquiv31.functor.map f = f := by
  obtain ⟨t,rfl⟩ := (DiagonalClasses.exacts (S.dg.hom x y) 0).mkQ_surjective f
  rfl

include aΓ in
theorem actualGammaIdentityLegOnAllEndomorphisms85 {J : Type} (N : BRTV.Coh R)
    (f : J → (N.M →ₗ[R] N.M)) :
    OnArrows (Route.identityLeg (actualSYReferenceSingularity31 k (R:=R)).model)
      (inc.obj (Γ N.M)) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N)
      (push inc (Γ N.M) (fun j => actualFiniteZeroClass85 Y Γ image (N:=N) (T:=N) (f j)))
      (fun j => (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=N) (N:=N) (f j)) := by
  apply onArrowsOfActualRouteHZeroIso85 _ _ _ _ _ (aΓ.app N)
  intro j
  rw [actualIdentityLegArrow85]
  exact aΓ.map N N (f j)

variable [IsLocalRing R]
variable (s : Fibre k R F) (u : ConstructedProjectiveQuartetInputs31 s) (a : Affine F)

include aΓ in
theorem actualCompositeCanonicalOrlovOnClosedMF85
    {J : Type} (X : Probe (P k I) (curvature F))
    (x : J → Ar X X 0) (h : ∀ j, (H X X).d 0 (x j) = 0) :
    OnArrows
      ((Route.identityLeg (actualSYReferenceSingularity31 k (R:=R)).model).trans
        ((u.orlov31 a).forward a))
      (inc.obj (Γ (s.cokernel X).M)) ((ordinary F).includeFree.obj X)
      (push inc (Γ (s.cokernel X).M) (fun j =>
        actualFiniteZeroClass85 Y Γ image (N:=s.cokernel X) (T:=s.cokernel X)
          (s.foldClosedCokerMap31 (x j) (h j))))
      (push (ordinary F).includeFree X (fun j => Table.degreeZero ⟨x j, h j⟩)) := by
  exact ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule (s.cokernel X),
    (fun j => (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=s.cokernel X)
      (N:=s.cokernel X) (s.foldClosedCokerMap31 (x j) (h j))),
    actualGammaIdentityLegOnAllEndomorphisms85 Y Γ image inc aΓ (s.cokernel X)
      (fun j => s.foldClosedCokerMap31 (x j) (h j)),
    actualQuartetOrlovOnRawClosedArrows85 s u a X x h⟩

#print axioms ActualGammaStalkNaturalSelection85.agree
#print axioms actualGammaIdentityLegOnAllEndomorphisms85
#print axioms actualCompositeCanonicalOrlovOnClosedMF85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
