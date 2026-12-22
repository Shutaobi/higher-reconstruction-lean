import HigherReconstruction.DiagonalWalkActualPanels31
import HigherReconstruction.DiagonalWalkActualSingletonGraded31
import HigherReconstruction.DiagonalWalkActualDenseClosure31
import HigherReconstruction.DiagonalSignedStandard

/-! Assemble the paper's native Standard. Keller inputs below concern
bijectivity of the same literal restriction, not a selected unrelated
equivalence or a pre-existing Standard. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalDGA DiagonalTower FormalDiagonalHessian
open Characteristic.DiagonalBar.Paint.Signed
universe u v
variable {k : Type u} [Field k]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000

/-- Keller §4.6(c),(b) in the split-generator case: these are the
actual framed probes built by visible shifts, cones and H⁰ retracts.
The embedding is literally full, and its only object is the marked K. -/
def LiteralKellerDense31 (k : Type u) [Field k] : Prop :=
  ∀ {A : Type (max u v)} [CommRing A] {p : Periodic A} (φ : k →+* A)
    (K : Probe A p) {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (q : Total F), (F.obj ()).val=K →
      ∀ r : ℤ, Function.Bijective (actualWalkPullH31 (A:=F) q r)

def actualWalkStandard31
    (Ls : ∀ C : Category.{u,max u v,0} k, LiteralLowenMuLaw31 C.dg)
    (Ll : ∀ C : Category.{u,max u v,(max u v)+1} k, LiteralLowenMuLaw31 C.dg)
    (Ks : LiteralKellerSameSize31.{u,v,0} k)
    (Kl : LiteralKellerSameSize31.{u,v,(max u v)+1} k)
    (Ka : LiteralKellerAcrossRight31.{u,v,(max u v)+1} k)
    (Kd : LiteralKellerDense31.{u,v} k) : Standard.{u,v} k where
  panels := actualWalkPanels31 (fun C => actualWalkBracketOfLowen31 (Ls C))
    (fun C => actualWalkBracketOfLowen31 (Ll C)) Ks Kl Ka
  graded U := actualSingletonGraded31 U (actualWalkBracketOfLowen31 (Ls (solo U)))
  bracket U := actualSingletonGerstenhaber31 U (actualWalkBracketOfLowen31 (Ls (solo U)))
  dense := by
    intro A _ p φ K U F q h
    exact actualWalkFullMap31_bij
      (actualWalkBracketOfLowen31 (Ls (solo U)))
      (actualWalkBracketOfLowen31 (Ll (framed φ (Cones.Thick φ K)))) q (Kd φ K F q h)

#print axioms actualWalkStandard31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
