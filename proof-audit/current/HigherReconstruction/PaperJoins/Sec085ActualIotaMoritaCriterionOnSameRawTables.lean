import HigherReconstruction.PaperJoins.Sec085FixedBoothActionThroughConstructedDrinfeldQuotient
import HigherReconstruction.DiagonalPeriodMatch
import HigherReconstruction.HHPeriodDGDescent

/-! The supplied strict split completion on the actual raw dg tables
already satisfies Keller's criterion for a Morita equivalence: quasi
fully faithful on each Hom complex, and every *same target object* a
retract in H⁰ of an image object. This does not assert that the raw
source and target are quasi-equivalent, nor require a new chosen Z.
The passage to the Morita model's universal property is the named
Keller input, not another internal compatibility. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open DiagonalTower (Quasi)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000
variable {k : Type u} [Field k] {O : Type v} {I : Type w}
variable {V : HigherReconstruction.Periodic.Cat.{u} O}
variable {K : HigherReconstruction.Periodic.Cat.{u} I}
variable [Enriched k V] [Enriched k K]
variable {W : DG k V} {Z : DG k K} {j : O → I} {ι : Functor V K j}

theorem actualSplitClosurePhysicalMapsQuasi85 (r : SplitClosure W Z ι) (X Y : O) :
    Quasi ((actualStrictConeFunctorFromOldDGArrow85 r.arrow).map X Y) :=
  r.arrow.actual.restricted_quasi X Y
    (fun n => (r.arrow.bijective_iff X Y n).mpr (r.closure.ff X Y n))

/-- Same actual object-level retract, read via the real H⁰ quotient
of chains. This realizes the summand half of the Morita criterion. -/
theorem actualSplitClosureEveryTargetPhysicalHZeroRetract85
    (r : SplitClosure W Z ι) (T : I) :
    ∃ (X : O) (a : Z.chain.table.Hom T (j X) 0)
      (b : Z.chain.table.Hom (j X) T 0),
      Z.chain.table.comp (zero_add (0:ℤ)) b a = Z.chain.table.ident T := by
  obtain ⟨X,i,p,hi,hp,e⟩ := r.closure.summands T
  let a := (Z.zeroClass T (j X)).symm ⟨i,hi⟩
  let b := (Z.zeroClass (j X) T).symm ⟨p,hp⟩
  refine ⟨X,a,b,?_⟩
  apply (Z.zeroClass T T).injective
  apply Subtype.ext
  rw [Z.composeClass,Z.unitClass]
  change K.mul ((Z.zeroClass T (j X)) ((Z.zeroClass T (j X)).symm ⟨i,hi⟩)).val
    ((Z.zeroClass (j X) T) ((Z.zeroClass (j X) T).symm ⟨p,hp⟩)).val = K.one T
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact e

#print axioms actualSplitClosurePhysicalMapsQuasi85
#print axioms actualSplitClosureEveryTargetPhysicalHZeroRetract85
end HigherReconstruction.Periodic.Cat.DG
end
