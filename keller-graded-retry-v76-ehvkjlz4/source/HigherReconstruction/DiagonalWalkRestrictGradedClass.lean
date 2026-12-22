import HigherReconstruction.DiagonalWalkRestrictDegree
import HigherReconstruction.DiagonalWalkRestrictClass
import HigherReconstruction.DiagonalSignedGraded

/-! # Literal restriction for integer-graded Hochschild presentations
This constructs and characterizes the degreewise class functions. It does
not build the Gerstenhaber operations, nor claim that the functions are
bijective. The one-object signed model needs no additional class data.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk

universe u v w a r s
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {F : L.Embedding M}
  {P : Model.{u,v,w,r} L} {Q : Model.{u,v,a,s} M}

set_option maxHeartbeats 450000
set_option maxRecDepth 5000

private abbrev zeroCycle (c : Cycle L 0) : Cycle L ((-1 : ℤ)+1) := c

/-- Every class can be represented by a literal signed cycle of its
degree, with precisely the signed coboundary relation.  This extends the
zero-degree presentation of the same Model, not of different groups. -/
structure GradedPresentation (P : Model.{u,v,w,r} L) where
  classOf : ∀ p : ℤ, Cycle L (p+1) → P.groups.X p
  onto : ∀ p, Function.Surjective (classOf p)
  exactness : ∀ p c e, classOf p c = classOf p e ↔ CohomologousAt (p:=p) c e
  zero : ∀ c : Cycle L 0, classOf (-1) (zeroCycle c) = P.cls c

namespace GradedPresentation
variable (A : GradedPresentation P) (B : GradedPresentation Q) (q : Total F)

/-- Degreewise restriction on the very same Hochschild class spaces. -/
def restrictClass (p : ℤ) (x : Q.groups.X p) : P.groups.X p :=
  A.classOf p (Cycle.restrict q (Classical.choose (B.onto p x)))

theorem restrictClass_cls (p : ℤ) (c : Cycle M (p+1)) :
    A.restrictClass B q p (B.classOf p c) = A.classOf p (Cycle.restrict q c) := by
  unfold restrictClass
  apply (A.exactness p _ _).mpr
  apply CohomologousAt.restrict q
  exact (B.exactness p _ _).mp (Classical.choose_spec (B.onto p (B.classOf p c)))

theorem restrictClass_unique (p : ℤ) (g : Q.groups.X p → P.groups.X p)
    (h : ∀ c : Cycle M (p+1), g (B.classOf p c) = A.classOf p (Cycle.restrict q c)) :
    g = A.restrictClass B q p := by
  funext x
  obtain ⟨c, rfl⟩ := B.onto p x
  rw [h c, A.restrictClass_cls B q p c]

theorem restrictClass_zero (x : Q.groups.X (-1)) :
    A.restrictClass B q (-1) x = P.restrictClass0 Q q x := by
  obtain ⟨c, rfl⟩ := Q.onto x
  calc
    A.restrictClass B q (-1) (Q.cls c) =
        A.restrictClass B q (-1) (B.classOf (-1) (zeroCycle c)) :=
      congrArg (A.restrictClass B q (-1)) (B.zero c).symm
    _ = A.classOf (-1) (Cycle.restrict q (zeroCycle c)) :=
      A.restrictClass_cls B q (-1) (zeroCycle c)
    _ = A.classOf (-1) (zeroCycle (Cycle.restrict q c)) := rfl
    _ = P.cls (Cycle.restrict q c) := A.zero _
    _ = P.restrictClass0 Q q (Q.cls c) := (P.restrictClass0_cls Q q c).symm

#print axioms restrictClass_cls
#print axioms restrictClass_unique
#print axioms restrictClass_zero
end GradedPresentation
end HigherReconstruction.PointRecovery.Morita.Hoch

namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v r
variable {k : Type u} [Field k] {U : DiagonalDGA.Algebra.{u,max u v} k}
  {P : Hoch.Model.{u,max u v,0,r} (Table.single U)}

/-- The previous one-object model supplies exactly this signed quotient.
In particular its Rel is not replaced by an unrelated relation. -/
def Graded.walkPresentation (G : Graded P) : Hoch.GradedPresentation P where
  classOf := G.classOf
  onto := G.onto
  exactness p c e := G.exactness p c e
  zero c := G.zero c

#print axioms Graded.walkPresentation
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
