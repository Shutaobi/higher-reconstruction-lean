import HigherReconstruction.PaperJoins.Sec085FixedBoothActionThroughConstructedDrinfeldQuotient
import HigherReconstruction.DiagonalBRTVTableHomLiftGradedOps31

/-! A specific old quotient row already carries a strict map on the old
raw complexes and kills each Intrinsic object. Construct on the actual
literal word quotient a strict map into *that very old W*, fixing all
marked source chains and contracting generators. Then compute its
cohomology on every original graded numerator and denominator, not just
on the identity, the regular summand, or H⁰. No converse lift into W is
assumed; no quasi-isomorphism or fullness has been presumed. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open DiagonalClasses (cls exacts onH onH_cls onCycles)
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGradeEquiv31_cls strictConeHomLift31)
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 950000
variable {k : Type u} [Field k]

/-- On a genuine input from the domain this is precisely the H map of
the supplied strict action, for all integer degrees. -/
theorem actualDrinfeldStrictExtensionOnBaseCohomology85
    {X : Type w} {Y : Type w} {T S : Table.{u,v,w} k X} {L : Table.{u,v,w} k Y}
    {P : X → Prop} {f : X → Y} {j : Table.StrictConeFunctor31 T S id}
    {g : Table.StrictConeFunctor31 T L f}
    {eps : ∀ A, P A → (S.hom A A).X (-1)} {target : ∀ A, P A → (L.hom (f A) (f A)).X (-1)}
    (e : Table.ExactDrinfeldStrictExtension31 j g eps target)
    (A B : X) (n : ℤ) (x : T.Hom A B n) :
    onH (e.extension.map A B) n (onH (j.map A B) n x) = onH (g.map A B) n x := by
  obtain ⟨z,rfl⟩ := (exacts (T.hom A B) n).mkQ_surjective x
  change HigherReconstruction.DiagonalClasses.cls (L.hom (f A) (f B)) n (onCycles (e.extension.map A B) n
      (onCycles (j.map A B) n z)) = HigherReconstruction.DiagonalClasses.cls (L.hom (f A) (f B)) n (onCycles (g.map A B) n z)
  exact congrArg (HigherReconstruction.DiagonalClasses.cls (L.hom (f A) (f B)) n) (Subtype.ext (e.onSource A B n z.val))

/-- Hom-up is identity on labels and honest chain-component up on a
strict dg map. Its cohomology square commutes for every n. -/
theorem actualStrictHomUpCommutesOnEveryGrade85 {X Y : Type w}
    {T : Table.{u,v,w} k X} {L : Table.{u,v,w} k Y} {f : X → Y}
    (g : Table.StrictConeFunctor31 T L f) (A B : X) (n : ℤ) (x : T.Hom A B n) :
    onH ((strictConeHomLift31 g).map A B) n (liftHGradeEquiv31 (T.hom A B) n x) =
      liftHGradeEquiv31 (L.hom (f A) (f B)) n (onH (g.map A B) n x) := by
  obtain ⟨z,rfl⟩ := (exacts (T.hom A B) n).mkQ_surjective x
  rfl

/-- A chosen original old quotient has a literal canonical comparison
section on the original source (not surjectivity of the comparison).
This is exactly the arrow-and-read input for a subsequent two-roof
comparison, including its same maps in the true graded Hom groups. -/
theorem actualChosenOldQReceivesPhysicalWordAndReadsAllOriginalGrades85
    {O : Type (u+1)} {C V : HigherReconstruction.Periodic.Cat.{u} O}
    [Enriched k C] [Enriched k V] {A : DG k C} {W : DG k V} {q : Functor C V id}
    (v : Quotient A W q C.Intrinsic) :
    let Q := constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic
    let L := liftTable W.chain.table
    ∃ eps : ∀ X, C.Intrinsic X → (L.hom X X).X (-1),
      (∀ X h, (L.hom X X).d (-1) (eps X h) = L.id X) ∧
      ∃ e : Table.ExactDrinfeldStrictExtension31 Q.ingress
        (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 v.arrow)) Q.epsilon eps,
      ∀ (X Y : O) (n : ℤ) (z : A.chain.table.Hom X Y n),
        q.atDeg X Y n (A.cohom X Y n (A.chain.changeH X Y n z)) =
        W.cohom X Y n (W.chain.changeH X Y n ((liftHGradeEquiv31 (W.chain.table.hom X Y) n).symm
          (onH (e.extension.map X Y) n (onH (Q.ingress.map X Y) n
            (liftHGradeEquiv31 (A.chain.table.hom X Y) n z))))) := by
  obtain ⟨eps,deps,⟨e⟩⟩ := actualFixedKillingArrowHasLiteralDrinfeldRestriction85 v.arrow v.kill
  refine ⟨eps,deps,e,?_⟩
  intro X Y n z
  let g := actualStrictConeFunctorFromOldDGArrow85 v.arrow
  let ut := liftHGradeEquiv31 (A.chain.table.hom X Y) n
  let uw := liftHGradeEquiv31 (W.chain.table.hom X Y) n
  have a := actualDrinfeldStrictExtensionOnBaseCohomology85 e X Y n (ut z)
  have b := actualStrictHomUpCommutesOnEveryGrade85 g X Y n z
  have d := (congrArg (fun w => uw.symm w) (a.trans b)).trans (uw.symm_apply_apply _)
  have center : q.atDeg X Y n (A.cohom X Y n (A.chain.changeH X Y n z)) =
      W.cohom X Y n (W.chain.changeH X Y n (onH (g.map X Y) n z)) :=
    Subtype.ext ((v.arrow.square X Y n (A.chain.changeH X Y n z)).trans
      (congrArg (fun x => (W.cohom X Y n x).val)
        (v.arrow.actual.change_natural X Y n z).symm))
  exact center.trans (congrArg (fun t => W.cohom X Y n (W.chain.changeH X Y n t)) d.symm)

#print axioms actualDrinfeldStrictExtensionOnBaseCohomology85
#print axioms actualStrictHomUpCommutesOnEveryGrade85
#print axioms actualChosenOldQReceivesPhysicalWordAndReadsAllOriginalGrades85
end HigherReconstruction.Periodic.Cat.DG
end