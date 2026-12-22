import D5ActualAffineCBHPathCartanMarked
import D5ActualAffineCBHPathMarkedExt

/-! The independent ordinary affine D₅ quotient is an initial marked
representation in the exact sense of the existing Extended.Universal
predicate. This is not an assertion that a geometric endomorphism ring
has already been given the needed marked representation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable {R : Type u} [CommRing R] {b : Weyl.Vec R}
variable {B : Type u} [Ring B] [Algebra R B] (H : Extended b B)

private def testValue : Extended.Letter → B
  | .point i => H.E i
  | .arrow a => H.X a
  | .out => H.U
  | .back => H.Z

private def testFree : Free R →ₐ[R] B := FreeAlgebra.lift R (testValue H)

private theorem testFree_letter (l : Extended.Letter) :
    testFree H (FreeAlgebra.ι R l) = testValue H l :=
  FreeAlgebra.lift_ι_apply (testValue H) l

theorem cartanTest_respects :
    ∀ ⦃x y⦄, Relation (actualD5AffineMoment b) x y → testFree H x = testFree H y := by
  intro x y h
  cases h with
  | ortho i j =>
    by_cases hij : i = j
    · simpa only [pathVertex, map_mul, testFree_letter, testValue, if_pos hij] using H.ortho i j
    · simpa only [pathVertex, map_mul, testFree_letter, testValue, if_neg hij, map_zero] using H.ortho i j
  | vertexUnit =>
    simpa only [pathVertex, map_add, map_one, testFree_letter, testValue] using H.one
  | source a =>
    simpa only [pathVertex, pathArrow, map_mul, testFree_letter, testValue] using H.source a
  | target a =>
    simpa only [pathVertex, pathArrow, map_mul, testFree_letter, testValue] using H.target a
  | sourceOut =>
    simpa only [pathVertex, pathOut, map_mul, testFree_letter, testValue] using H.sourceU
  | targetOut =>
    simpa only [pathVertex, pathOut, map_mul, testFree_letter, testValue] using H.targetU
  | sourceBack =>
    simpa only [pathVertex, pathBack, map_mul, testFree_letter, testValue] using H.sourceZ
  | targetBack =>
    simpa only [pathVertex, pathBack, map_mul, testFree_letter, testValue] using H.targetZ
  | extra =>
    simpa only [pathOut, pathBack, pathVertex, map_mul, map_smul, testFree_letter, testValue] using H.extra
  | first =>
    simpa only [pathArrow, pathVertex, map_mul, map_smul, testFree_letter, testValue] using H.first
  | second =>
    simpa only [pathArrow, pathVertex, pathOut, pathBack, map_mul, map_sub, map_smul,
      testFree_letter, testValue] using H.second
  | fork =>
    simpa only [pathArrow, pathVertex, map_mul, map_add, map_sub, map_smul, testFree_letter,
      testValue] using H.fork
  | pos =>
    simpa only [pathArrow, pathVertex, map_mul, map_smul, testFree_letter, testValue] using H.pos
  | neg =>
    simpa only [pathArrow, pathVertex, map_mul, map_smul, testFree_letter, testValue] using H.neg

def cartanTestRead : Pi (actualD5AffineMoment b) →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨testFree H, cartanTest_respects H⟩

private theorem cartanTestRead_letter (l : Extended.Letter) :
    cartanTestRead H (q (actualD5AffineMoment b) (FreeAlgebra.ι R l)) = testValue H l :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R (testFree H)
    (cartanTest_respects H) (FreeAlgebra.ι R l)).trans (testFree_letter H l)

theorem cartanMarked_isUniversal (b : Weyl.Vec R) : Universal (cartanMarked b) := by
  intro T instT algT D
  let f := cartanTestRead D
  have he : ∀ i, f ((cartanMarked b).E i) = D.E i :=
    fun i => cartanTestRead_letter D (.point i)
  have hx : ∀ a, f ((cartanMarked b).X a) = D.X a :=
    fun a => cartanTestRead_letter D (.arrow a)
  have hu : f (cartanMarked b).U = D.U := cartanTestRead_letter D .out
  have hz : f (cartanMarked b).Z = D.Z := cartanTestRead_letter D .back
  refine ⟨f, ⟨he, hx, hu, hz⟩, ?_⟩
  intro g hg
  exact algebraHom_ext_on_marked_generators (actualD5AffineMoment b)
    (fun i => (hg.1 i).trans (he i).symm) (fun a => (hg.2.1 a).trans (hx a).symm)
    (hg.2.2.1.trans hu.symm) (hg.2.2.2.trans hz.symm)

#print axioms cartanTest_respects
#print axioms cartanMarked_isUniversal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
