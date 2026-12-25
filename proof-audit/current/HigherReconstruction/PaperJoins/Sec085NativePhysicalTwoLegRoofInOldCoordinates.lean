import HigherReconstruction.PaperJoins.Sec085PhysicalQuasiLegRetainsOldRawVacantQuasi
import HigherReconstruction.PaperJoins.Sec085CanonicalPhysicalStrictFunctorGivesOldRoofWithoutTrianglePostulate
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroArbitraryComp31

/-! Read an actual native two-leg dg roof in the old coordinates.
The middle is freely chosen as the true canonical totalization of
its physical table, with only its raw triangle flag vacated. Both
old endpoints and all their genuine H* arrows remain unchanged.
The physical left leg is quasi-fully faithful and H⁰ dense, and the
physical compatibility is read on each genuine native degree.
Extension of the natural square to the whole Hom is proved, not
a supplied old Roof or arbitrary total-H triangle action. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalClasses (onH onH_cls exacts)
universe u v w z
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
section Middle
variable {k : Type u} [Field k] {M : Type v} {O : Type w}
variable (S : Table.{u,u,v} k M)
variable {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
variable (A : DG k C)
variable {p : M → O}
variable (l : S.StrictConeFunctor31 A.chain.table p)

def actualNativeMiddleReadStrict85 :
    Table.StrictConeFunctor31 (actualNativeTableOldWorld85 S).B.chain.table S id :=
  let e := actualNativeTableOldWorldReadEmbedding85 S
  { map := e.arrow.f, unit := e.arrow.one, comp := e.arrow.mul }

def actualNativeMiddleLeftPhysical85 :
    Table.StrictConeFunctor31 (actualNativeTableOldWorld85 S).B.chain.table A.chain.table p :=
  TableHomLift31.strictConeThen31 (actualNativeMiddleReadStrict85 S) l

def actualNativeMiddleLeftHStar85 (readA : GenuineOldPeriodicDGRead85 A) :
    Functor (actualNativeTableOldWorld85 S).G C p :=
  actualOldCohomFunctorOfPhysicalStrictTable85 (actualNativeTableOldWorld85 S).B A
    (actualNativeMiddleLeftPhysical85 S A l)
    (actualNativeOldWorldCohomologicalHomIsInternal85 S)
    (actualCanonicalSourceStrictFunctorRequiresNoTrianglePostulate85 S A
      (actualNativeMiddleLeftPhysical85 S A l) readA)

def actualNativeMiddleLeftStrict85 (readA : GenuineOldPeriodicDGRead85 A) :
    Strict (actualNativeTableOldWorld85 S).B.withRawVacantTriangles85 A (actualNativeMiddleLeftHStar85 S A l readA) :=
  actualOldStrictFromChainsAndOriginalTriangleLaw85 (actualNativeTableOldWorld85 S).B.withRawVacantTriangles85 A
    (actualStrictDGTableLiftFromSeparateRawPresentation85
      (A:=(actualNativeTableOldWorld85 S).B.chain) (D:=A.chain) (actualNativeMiddleLeftPhysical85 S A l))
    (actualNativeOldWorldCohomologicalHomIsInternal85 S)
    (actualCanonicalSourceStrictFunctorRequiresNoTrianglePostulate85 S A
      (actualNativeMiddleLeftPhysical85 S A l) readA)

theorem actualNativeMiddleLeftStrictQuasi85 (readA : GenuineOldPeriodicDGRead85 A)
    (ff : ∀ X Y : M, ∀ n : ℤ, Function.Bijective (onH (l.map X Y) n))
    (dense : ∀ Y : O, ∃ X : M, Nonempty (A.chain.table.Match (p X) Y)) :
    (actualNativeMiddleLeftStrict85 S A l readA).Quasi := by
  refine actualRawVacantStrictLegIsQuasiOfPhysical85
    (actualNativeTableOldWorld85 S).B A (actualNativeMiddleLeftPhysical85 S A l)
    (actualNativeOldWorldCohomologicalHomIsInternal85 S)
    (actualCanonicalSourceStrictFunctorRequiresNoTrianglePostulate85 S A
      (actualNativeMiddleLeftPhysical85 S A l) readA) ?_ dense
  intro X Y n
  let e := actualNativeTableOldWorldReadEmbedding85 S
  let w := actualNativeTableOldWorldWrite85 S
  have be : Function.Bijective (onH (e.arrow.f X Y) n) := by
    constructor
    · intro x y h
      have e₁ := actualCanonicalOldWriteReadOnH85 S X Y n x
      have e₂ := actualCanonicalOldWriteReadOnH85 S X Y n y
      exact e₁.symm.trans ((congrArg (onH (w.map X Y) n) h).trans e₂)
    · intro y
      exact ⟨onH (w.map X Y) n y,actualCanonicalOldReadWriteOnH85 S X Y n y⟩
  have hmap : (onH ((actualNativeMiddleLeftPhysical85 S A l).map X Y) n :
      (actualNativeTableOldWorld85 S).B.chain.table.Hom X Y n → A.chain.table.Hom (p X) (p Y) n) =
      fun a => onH (l.map X Y) n (onH (e.arrow.f X Y) n a) := by
    funext a
    obtain ⟨z,rfl⟩ := (exacts ((actualNativeTableOldWorld85 S).enhancement.dg.hom X Y) n).mkQ_surjective a
    simp only [onH_cls]
    exact congrArg (fun x => (exacts (A.chain.table.hom (p X) (p Y)) n).mkQ x) (Subtype.ext rfl)
  rw [hmap]
  exact (ff X Y n).comp be

end Middle

section TwoLeg
variable {k : Type u} [Field k] {M O : Type w} {U : Type z}
variable (S : Table.{u,u,w} k M)
variable {C : HigherReconstruction.Periodic.Cat.{u} O}
variable {D : HigherReconstruction.Periodic.Cat.{u} U}
variable [Enriched k C] [Enriched k D]
variable (A : DG k C) (L : DG k D)
variable {p : M → O} {q : M → U} {f : O → U}
variable (l : S.StrictConeFunctor31 A.chain.table p)
variable (r : S.StrictConeFunctor31 L.chain.table q)

/-- Given the physical dg roof and the square on its literal native
graded classes, the old Roof is a derived object. The old midpoint
H* functors themselves were forced by the physical strict arrows. -/
def actualOldRoofFromNativePhysicalTwoLegs85
    (readA : GenuineOldPeriodicDGRead85 A) (readL : GenuineOldPeriodicDGRead85 L)
    (ff : ∀ X Y : M, ∀ n : ℤ, Function.Bijective (onH (l.map X Y) n))
    (dense : ∀ Y : O, ∃ X : M, Nonempty (A.chain.table.Match (p X) Y))
    (F : Functor C D f)
    (iso : ∀ X : M, D.Iso (f (p X)) (q X) 0)
    (hsq : ∀ (X Y : M) (n : ℤ) (z : S.Hom X Y n),
      D.mul (F.map ((actualNativeMiddleLeftHStar85 S A l readA).map
        (actualNativeTestPeriodicGrade31 S X Y n z).val)) (iso Y).hom =
      D.mul (iso X).hom ((actualNativeMiddleLeftHStar85 S L r readL).map
        (actualNativeTestPeriodicGrade31 S X Y n z).val)) :
    Roof A L F where
  M := M
  S := (actualNativeTableOldWorld85 S).G
  enr := (actualNativeTableOldWorld85 S).enr
  middle := (actualNativeTableOldWorld85 S).B.withRawVacantTriangles85
  leftObj := p
  rightObj := q
  left := actualNativeMiddleLeftHStar85 S A l readA
  right := actualNativeMiddleLeftHStar85 S L r readL
  p := actualNativeMiddleLeftStrict85 S A l readA
  t := actualNativeMiddleLeftStrict85 S L r readL
  left_qi := actualNativeMiddleLeftStrictQuasi85 S A l readA ff dense
  agree :=
    { iso := iso
      square := by
        letI : Enriched k (actualNativeTableOldWorld85 S).G :=
          (actualNativeTableOldWorld85 S).enr
        intro X Y a
        refine actualChainsFiniteHomogeneousInduction85 ((actualNativeTableOldWorld85 S).G.space k X Y)
          (actualNativeOldWorldCohomologicalHomIsInternal85 S X Y)
          (fun b =>
            D.mul (F.map ((actualNativeMiddleLeftHStar85 S A l readA).map b)) (iso Y).hom =
            D.mul (iso X).hom ((actualNativeMiddleLeftHStar85 S L r readL).map b)) ?_ ?_ ?_ a
        · simp only [map_zero,D.zero_mul,D.mul_zero]
        · intro n b
          obtain ⟨z,hz⟩ := (actualNativeTestPeriodicGrade31 S X Y n).surjective b
          rw [← hz]
          exact hsq X Y n z
        · intro b c hb hc
          rw [map_add,map_add,map_add,D.add_mul,D.mul_add,hb,hc] }

#print axioms actualNativeMiddleLeftStrictQuasi85
#print axioms actualOldRoofFromNativePhysicalTwoLegs85
end TwoLeg
end HigherReconstruction.Periodic.Cat.DG
end