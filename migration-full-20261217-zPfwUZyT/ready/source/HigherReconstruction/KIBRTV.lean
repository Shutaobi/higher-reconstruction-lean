import HigherReconstruction.KIFrame
import HigherReconstruction.KDCorner

/-! BRTV Theorem 2.49 with both idempotent-completed models and the ordinary coker(d₁) object normalization exhibited. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ}
  {i j l : ℤ}
open FiniteQuotient.Recognition.Periodic
variable {R M : Type u} [CommRing R] [Algebra S R] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower S R M] (h : Hyp S R)
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
variable (Y : Cat.World.{u,u+1} k)
  (Γ : ∀ (U : Type u) [AddCommGroup U] [Module R U] [Module.Finite R U], Y.O)

/-- A particular pair of chosen models after adjoining summands.
The raw embeddings are only required to be quasi-fully faithful.
The route is in the direction inverse to ordinary cokernel.
No naturality on H⁰ or compatibility with a chosen period is built in. -/
structure Orlov where
  matrix : Category.{u,u,u+1} k
  singular : Category.{u,u,u+1} k
  start : (world k h.w).dg.Embedding matrix.dg
  finish : Y.enhancement.dg.Embedding singular.dg
  compare : Route singular matrix
  cokernel : ∀ U : Probe S (AddMonoidAlgebra.single 1 h.w),
    letI := modR h U
    letI := finR h U
    compare.carries (finish.obj (Γ (Fold.cok U))) (start.obj U)

namespace Orlov
variable {h Y Γ} (o : Orlov h Y Γ)

def unroll (F : MF S h.w m n) :
    letI := modR h (X F)
    letI := finR h (X F)
    COS.Zigzag (Roll.L k F) (Y.B.endDG (Γ (Fold.cok (X F)))) := by
  letI := modR h (X F)
  letI := finR h (X F)
  exact (quotient (C:=o.matrix) (D:=o.singular) Y F _ o.start o.finish
    o.compare (o.cokernel (X F))).some

variable [Module.Finite R M] {F : MF S h.w m n} (U : Frame F M)
  (image : ExactImage R Y.G Γ)

def identify :
    letI := modR h (X F)
    letI := finR h (X F)
    Y.G.Iso (Γ (Fold.cok (X F))) (Γ M) 0 := by
  letI := modR h (X F)
  letI := finR h (X F)
  exact image.equivImage (represented U)

def atModule : COS.Zigzag (Roll.L k F) (Y.B.endDG (Γ M)) := by
  letI := modR h (X F)
  letI := finR h (X F)
  exact Cat.DG.Interval.across Y.B (identify U image) (o.unroll F)

theorem action (j : ℤ) (x : COS.H (Roll.L k F) j) :
    letI := modR h (X F)
    letI := finR h (X F)
    Y.B.cohom (Γ M) (Γ M) j ((o.atModule U image).equiv j x) =
      (identify U image).transport j (Y.B.cohom _ _ j ((o.unroll F).equiv j x)) := by
  letI := modR h (X F)
  letI := finR h (X F)
  exact (Cat.DG.Interval.across_H Y.B (identify U image) (o.unroll F) j x).symm

#print axioms unroll
#print axioms atModule
#print axioms action
end Orlov

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
