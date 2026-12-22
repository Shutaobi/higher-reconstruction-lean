import HigherReconstruction.JTInput
import HigherReconstruction.JTTensor

/-!
# Three corners with exactly their adic topologies

Each test map is the restriction of the coefficient chart, followed
by the projection dual to inclusion of the corresponding test space.
Thus the maps and their visible coordinates are not arbitrary
isomorphisms on completed words.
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

namespace Coeff
variable (c : Coeff I X S)
local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000


def l : N R X →ₗ[k] Dual k S.data.pointed.de.R := Split.restricted S.data.pointed.de c.E (left R X).subtype
def r : M R X →ₗ[k] Dual k S.data.pointed.ed.R := Split.restricted S.data.pointed.ed c.E (right R X).subtype
def m : R →ₗ[k] Dual k S.data.pointed.ede.R := Split.restricted S.data.pointed.ede c.E (insertMiddle R X)

theorem l_eval (x : N R X) : S.data.pointed.de.onto.pc.f (c.l x) = c.E x.val :=
  Split.recover S.data.pointed.de c.E (left R X).subtype (cutR R X) (retractL R X) c.projL x

theorem r_eval (y : M R X) : S.data.pointed.ed.onto.pc.f (c.r y) = c.E y.val :=
  Split.recover S.data.pointed.ed c.E (right R X).subtype (cutLeft R X) (retractR R X) c.projR y

theorem m_eval (hc : Function.Bijective (scalar R X)) (x : R) :
    S.data.pointed.ede.onto.pc.f (c.m x) = c.E (x • X.e) :=
  Split.recover S.data.pointed.ede c.E (insertMiddle R X) (readMiddle R X hc) (retractM R X hc) (c.projM hc) x

theorem l_test : Tests (moduleMk k R (N R X) I) c.l :=
  Split.tests S.data.pointed.de c.E (left R X).subtype (cutR R X) (retractL R X) c.projL c.tests

theorem r_test : Tests (moduleMk k R (M R X) I) c.r :=
  Split.tests S.data.pointed.ed c.E (right R X).subtype (cutLeft R X) (retractR R X) c.projR c.tests

theorem m_test (hc : Function.Bijective (scalar R X)) :
    Tests (fun j => (ringMk k R I j).toLinearMap) c.m :=
  (Split.tests S.data.pointed.ede c.E (insertMiddle R X) (readMiddle R X hc) (retractM R X hc) (c.projM hc) c.tests).ring

#print axioms l_test
#print axioms m_test
#print axioms r_test
end Coeff
end HigherReconstruction.PCDual.Joint
