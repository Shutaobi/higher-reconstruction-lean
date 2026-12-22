import HigherReconstruction.JTRetract
import HigherReconstruction.OGChain

/-!
# The initial coefficient chart and its R-linear projectors

I is an arbitrary ideal here. Input: coordinates on Λ as a topological
unital k-algebra concentrated in degree zero, with the marked vertex.
No corner charts or bar comparison maps are specified.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

structure Coeff (I : Ideal R) (X : HigherReconstruction.HAdjoin.Data k Λ)
    (S : Ordinary.PC k) where
  E : Λ ≃ₗ[k] S.space.E
  cont : @Continuous _ _ (adicBasis I Λ).topology (weak k S.space.V) E
  inv : @Continuous _ _ (weak k S.space.V) (adicBasis I Λ).topology E.symm
  grade : ∀ a : Λ, E a ∈ S.space.data.pc.C 0
  one : E 1 = S.unit.one
  vertex : E X.e = S.data.pointed.e
  mul : ∀ a b : Λ, E (a*b) = S.data.pointed.mul (E a) (E b)

namespace Coeff
variable (c : Coeff I X S)

theorem tests : Tests (moduleMk k R Λ I) c.E.toLinearMap :=
  adic_tests _ c.cont c.inv

omit [Algebra k R] [IsScalarTower k R Λ]
include c in
theorem all_zero (l : S.space.E) : l ∈ S.space.data.pc.C 0 := by
  obtain ⟨a,rfl⟩ := c.E.surjective l
  exact c.grade a

section Projection
variable (R X)

def cutLeft : Λ →ₗ[R] M R X where
  toFun a := ⟨X.e*a,by
    change X.e * (X.e * a) = X.e * a
    rw [← mul_assoc,show X.e*X.e=X.e from X.words.he]⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

def insertMiddle : R →ₗ[R] Λ := (corner R X).subtype.comp (scalar R X)

theorem insert_val (r : R) : insertMiddle R X r = r • X.e := rfl

theorem retractL (x : N R X) : cutR R X ((left R X).subtype x) = x :=
  Subtype.ext (fixesL R X x)

theorem retractR (x : M R X) : cutLeft R X ((right R X).subtype x) = x :=
  Subtype.ext (fixesR R X x)

variable (hc : Function.Bijective (scalar R X))

def readMiddle : Λ →ₗ[R] R :=
  (coefficient R X hc).toLinearMap.comp ((closeR R X).comp (cutLeft R X))

theorem read_val (a : Λ) : insertMiddle R X (readMiddle R X hc a) = X.e*a*X.e :=
  congrArg Subtype.val (scalar_coefficient R X hc (closeR R X (cutLeft R X a)))

theorem retractM (r : R) : readMiddle R X hc (insertMiddle R X r) = r := by
  apply hc.injective
  apply Subtype.ext
  change insertMiddle R X (readMiddle R X hc (insertMiddle R X r)) = insertMiddle R X r
  rw [read_val,insert_val,mul_smul_comm,smul_mul_assoc,
    show X.e*X.e=X.e from X.words.he,show X.e*X.e=X.e from X.words.he]

end Projection

theorem projL (a : Λ) :
    S.data.pointed.de.toArrow.pc.f (c.E a) = c.E ((left R X).subtype (cutR R X a)) := by
  change S.data.pointed.right.pc.f (c.E a) = c.E (a * X.e)
  rw [Pointed.right_eq,c.mul,c.vertex]

theorem projR (a : Λ) :
    S.data.pointed.ed.toArrow.pc.f (c.E a) = c.E ((right R X).subtype (cutLeft R X a)) := by
  change S.data.pointed.left.pc.f (c.E a) = c.E (X.e * a)
  rw [Pointed.left_eq,c.mul,c.vertex]

theorem projM (hc : Function.Bijective (scalar R X)) (a : Λ) :
    S.data.pointed.ede.toArrow.pc.f (c.E a) = c.E (insertMiddle R X (readMiddle R X hc a)) := by
  change S.data.pointed.both.pc.f (c.E a) = _
  rw [Pointed.both_eq,read_val,c.mul,c.mul,c.vertex]

#print axioms tests
#print axioms projL
#print axioms projR
#print axioms projM
end Coeff
end HigherReconstruction.PCDual.Joint
