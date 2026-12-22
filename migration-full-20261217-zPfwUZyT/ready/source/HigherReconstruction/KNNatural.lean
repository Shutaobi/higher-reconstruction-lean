import HigherReconstruction.KLCoker
import HigherReconstruction.KMUnroll

/-! Precisely the labelled square needed from the chosen Orlov route for this one actual matrix factorization. -/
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
open Assemble HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
variable {h} {Y : Cat.World.{u,u+1} k}
  {Γ : ∀ (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V], Y.O}
  (o : Orlov h Y Γ) (image : ExactImage R Y.G Γ) (F : MF S h.w m n)

def sLabel :
    letI := modR h (X F)
    letI := finR h (X F)
    F.ZE k → Y.enhancement.dg.Hom (Γ (Fold.cok (X F))) (Γ (Fold.cok (X F))) 0 := by
  letI := modR h (X F)
  letI := finR h (X F)
  exact fun y => (Y.B.zeroClass _ _).symm ⟨image.map (probeEnd y),image.grade _⟩

namespace Orlov

/-- Degree-zero arrow normalization, only on the even cycles of F.
This refers to maps of actual probes and their ordinary cokernels, not to
a quasi-isomorphism between their endomorphism dg algebras. -/
def Natural : Prop :=
  letI := modR h (X F)
  letI := finR h (X F)
  let V := Γ (Fold.cok (X F))
  OnArrows o.compare (o.finish.obj V) (o.start.obj (X F))
    (push o.finish V (sLabel image F)) (push o.start (X F) mLabel)

theorem marked_cokernel (n₀ : o.Natural image F) :
    letI := modR h (X F)
    letI := finR h (X F)
    let V := Γ (Fold.cok (X F))
    ∃ z : COS.Zigzag (Roll.L k F) (Y.B.endDG V), ∀ y : F.ZE k,
      Y.B.cohom V V 0 (z.equiv 0 ((Roll.classesE k F (i:=0) rfl).q y)) =
        ⟨image.map (probeEnd y),image.grade _⟩ := by
  letI := modR h (X F)
  letI := finR h (X F)
  obtain ⟨z,hz⟩ := routed Y F (Γ (Fold.cok (X F))) o.start o.finish o.compare (sLabel image F) n₀
  exact ⟨z,fun y => (hz y).trans ((Y.B.zeroClass _ _).apply_symm_apply _)⟩

variable [Module.Finite R M] {F} (U : Frame F M)

theorem marked_module (n₀ : o.Natural image F) :
    ∃ z : COS.Zigzag (Roll.L k F) (Y.B.endDG (Γ M)), ∀ y : F.ZE k,
      (Y.B.cohom (Γ M) (Γ M) 0 (z.equiv 0 ((Roll.classesE k F (i:=0) rfl).q y))).val =
        image.map (U.act y) := by
  letI := modR h (X F)
  letI := finR h (X F)
  obtain ⟨z,hz⟩ := o.marked_cokernel image F n₀
  refine ⟨Cat.DG.Interval.across Y.B (identify U image) z,fun y => ?_⟩
  rw [←Cat.DG.Interval.across_H,hz y]
  exact conjugate y U image

#print axioms marked_cokernel
#print axioms marked_module
end Orlov

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
