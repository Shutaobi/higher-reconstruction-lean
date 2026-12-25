import HigherReconstruction.PaperJoins.Sec085NativePhysicalTwoLegRoofInOldCoordinates
import HigherReconstruction.PaperJoins.Sec085FixedBoothActionThroughConstructedDrinfeldQuotient

/-! Exactly characterize the old represented Roofs by genuine small
physical native two-leg roofs. Existing old middles do not have to
have a well-chosen raw or total-H display: their strict maps and
actual chain tables determine the physical middle, and the old
natural square restricts to each of its genuine native classes.
Conversely the new canonical middle realizes the old exact roof.
This is the internal model dictionary needed by the named Drinfeld
and Morita quasi-functor universal statements. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalClasses (onH onH_cls exacts onH_bij)
universe u v w z
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
variable {k : Type u} [Field k]
variable {O : Type v} {U : Type w}
variable {C : HigherReconstruction.Periodic.Cat.{u} O}
variable {D : HigherReconstruction.Periodic.Cat.{u} U}
variable [Enriched k C] [Enriched k D]
variable (A : DG k C) (L : DG k D)

theorem actualOldStrictMapOnPhysicalClass85 {f : O → U} {F : Functor C D f}
    (s : Strict A L F) (X Y : O) (n : ℤ) (z : A.chain.table.Hom X Y n) :
    F.map (A.gradeClass X Y n z).val =
      (L.gradeClass (f X) (f Y) n
        (onH ((actualStrictConeFunctorFromOldDGArrow85 s).map X Y) n z)).val := by
  change F.map (A.cohom X Y n (A.chain.changeH X Y n z)).val =
    (L.cohom (f X) (f Y) n
      (L.chain.changeH (f X) (f Y) n (onH (s.actual.restricted X Y) n z))).val
  rw [s.square,s.actual.change_natural]

section NativeMiddle
variable {M : Type z} (S : Table.{u,u,z} k M) {p : M → O}
variable (l : S.StrictConeFunctor31 A.chain.table p)

theorem actualNativeMiddleHStarOnNativeClass85 (readA : GenuineOldPeriodicDGRead85 A)
    (X Y : M) (n : ℤ) (z : S.Hom X Y n) :
    (actualNativeMiddleLeftHStar85 S A l readA).map
        (actualNativeTestPeriodicGrade31 S X Y n z).val =
      (A.gradeClass (p X) (p Y) n (onH (l.map X Y) n z)).val := by
  let J := actualNativeTableOldWorldWrite85 S
  let E := actualNativeTableOldWorldReadEmbedding85 S
  let G := actualNativeMiddleLeftPhysical85 S A l
  let span := actualNativeOldWorldCohomologicalHomIsInternal85 S
  let action := fun X Y => actualHStarTotalOfOriginalChain85 (actualNativeTableOldWorld85 S).B.withRawVacantTriangles85 A
    (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=(actualNativeTableOldWorld85 S).B.chain) (D:=A.chain) G) span X Y
  let z' := onH (J.map X Y) n z
  have hmap (a : (actualNativeTableOldWorld85 S).B.chain.table.Hom X Y n) :
      onH (G.map X Y) n a = onH (l.map X Y) n (onH (E.arrow.f X Y) n a) := by
    obtain ⟨x,rfl⟩ := (exacts ((actualNativeTableOldWorld85 S).enhancement.dg.hom X Y) n).mkQ_surjective a
    simp only [onH_cls]
    exact congrArg (fun x => (exacts (A.chain.table.hom (p X) (p Y)) n).mkQ x) (Subtype.ext rfl)
  change action X Y (actualNativeTestPeriodicGrade31 S X Y n z).val = _
  calc
    _ = action X Y ((actualNativeTableOldWorld85 S).B.gradeClass X Y n z').val :=
      congrArg (action X Y) (actualCanonicalOldWriteCohomGradeRead85 S X Y n z).symm
    _ = (A.gradeClass (p X) (p Y) n (onH (G.map X Y) n z')).val :=
      actualHStarTotalOnPhysicalTableClass85 (actualNativeTableOldWorld85 S).B A G span X Y n z'
    _ = _ := by
      have hr : onH (E.arrow.f X Y) n z' = z :=
        actualCanonicalOldReadWriteOnH85 S X Y n z
      exact congrArg (fun a => (A.gradeClass (p X) (p Y) n a).val)
        ((hmap z').trans (congrArg (fun a => onH (l.map X Y) n a) hr))

end NativeMiddle

/-- Only a physical middle of the originally specified universes,
its literal p/t, and a natural square on genuine H^n classes. -/
def NativePhysicalSmallRoofWitness85 {f : O → U} (F : Functor C D f)
    (readA : GenuineOldPeriodicDGRead85 A) (readL : GenuineOldPeriodicDGRead85 L) : Prop :=
  ∃ (M : Type v) (T : Table.{u,u,v} k M) (p : M → O) (q : M → U)
    (l : T.StrictConeFunctor31 A.chain.table p) (r : T.StrictConeFunctor31 L.chain.table q),
    (∀ X Y : M, ∀ n : ℤ, Function.Bijective (onH (l.map X Y) n)) ∧
    (∀ Y : O, ∃ X : M, Nonempty (A.chain.table.Match (p X) Y)) ∧
    ∃ iso : ∀ X : M, D.Iso (f (p X)) (q X) 0,
      ∀ (X Y : M) (n : ℤ) (z : T.Hom X Y n),
        D.mul (F.map ((actualNativeMiddleLeftHStar85 T A l readA).map
          (actualNativeTestPeriodicGrade31 T X Y n z).val)) (iso Y).hom =
        D.mul (iso X).hom ((actualNativeMiddleLeftHStar85 T L r readL).map
          (actualNativeTestPeriodicGrade31 T X Y n z).val)

theorem oldRoofIffGenuineNativeSmallPhysicalRoof85 {f : O → U} (F : Functor C D f)
    (readA : GenuineOldPeriodicDGRead85 A) (readL : GenuineOldPeriodicDGRead85 L) :
    Nonempty (Roof A L F) ↔ NativePhysicalSmallRoofWitness85 A L F readA readL := by
  constructor
  · rintro ⟨b⟩
    letI : Enriched k b.S := b.enr
    let T := b.middle.chain.table
    let p := actualStrictConeFunctorFromOldDGArrow85 b.p
    let q := actualStrictConeFunctorFromOldDGArrow85 b.t
    refine ⟨b.M,T,b.leftObj,b.rightObj,p,q,?_,?_,b.agree.iso,?_⟩
    · intro X Y n
      exact onH_bij (p.map X Y) (b.p.actual.restricted_quasi X Y (b.left_qi.1 X Y)) n
    · intro Y
      obtain ⟨X,⟨e⟩⟩ := b.left_qi.2 Y
      exact ⟨X,A.isomorphism e⟩
    · intro X Y n z
      have hl : (actualNativeMiddleLeftHStar85 T A p readA).map
          (actualNativeTestPeriodicGrade31 T X Y n z).val =
          b.left.map (b.middle.gradeClass X Y n z).val :=
        (actualNativeMiddleHStarOnNativeClass85 A T p readA X Y n z).trans
          (actualOldStrictMapOnPhysicalClass85 b.middle A b.p X Y n z).symm
      have hr : (actualNativeMiddleLeftHStar85 T L q readL).map
          (actualNativeTestPeriodicGrade31 T X Y n z).val =
          b.right.map (b.middle.gradeClass X Y n z).val :=
        (actualNativeMiddleHStarOnNativeClass85 L T q readL X Y n z).trans
          (actualOldStrictMapOnPhysicalClass85 b.middle L b.t X Y n z).symm
      rw [hl,hr]
      exact b.agree.square (b.middle.gradeClass X Y n z).val
  · rintro ⟨M,T,p,q,l,r,hff,dense,iso,hsq⟩
    exact ⟨actualOldRoofFromNativePhysicalTwoLegs85 T A L l r readA readL hff dense F iso hsq⟩

#print axioms actualOldStrictMapOnPhysicalClass85
#print axioms actualNativeMiddleHStarOnNativeClass85
#print axioms oldRoofIffGenuineNativeSmallPhysicalRoof85
end HigherReconstruction.Periodic.Cat.DG
end
