import HigherReconstruction.KLEven
import HigherReconstruction.KIBRTV

/-! The cokernel map induced by the degree-zero block, independent of the chosen presentation of its module. -/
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
variable {h} {F : MF S h.w m n} (y : F.ZE k)

def onMatrix : Module.End S F.Coker :=
  (LinearMap.range F.d₁).mapQ (LinearMap.range F.d₁) y.val.1 (by
    rintro _ ⟨x,rfl⟩
    exact ⟨y.val.2 x,Frame.commute y x⟩)

def probeEnd : letI := modR h (X F); Module.End R (Fold.cok (X F)) := by
  letI := modR h (X F)
  let e := (cok F).symm.toLinearMap.comp ((onMatrix y).comp (cok F).toLinearMap)
  exact { e.toAddMonoidHom with map_smul' := fun r x => map_smul e (h.onto r).choose x }

theorem probeEnd_mk (x : (X F).obj.part 0) : 
    letI := modR h (X F)
    probeEnd y (Submodule.Quotient.mk x) = Submodule.Quotient.mk (onZero y x) := by
  letI := modR h (X F)
  apply (cok F).injective
  change cok F ((cok F).symm (onMatrix y (cok F (Submodule.Quotient.mk x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  change F.proj (y.val.1 ((finite F).unpackE (basis S n) (basis S m) x)) =
    F.proj ((finite F).unpackE (basis S n) (basis S m) (onZero y x))
  rw [onZero_block]

variable (U : Frame F M)

theorem commuting (x : Fold.cok (X F)) :
    letI := modR h (X F)
    represented U (probeEnd y x) = U.act y (represented U x) := by
  letI := modR h (X F)
  obtain ⟨x,rfl⟩ := (LinearMap.range (Fold.d₁ (X F))).mkQ_surjective x
  rw [Submodule.mkQ_apply,probeEnd_mk,represented_mk,represented_mk,U.act_on,onZero_block]

open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
variable [Module.Finite R M] {Y : Cat.World.{u,u+1} k}
  {Γ : ∀ (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V], Y.O}
  (image : ExactImage R Y.G Γ)

theorem conjugate :
    letI := modR h (X F)
    letI := finR h (X F)
    ((Orlov.identify U image).transport 0
      ⟨image.map (probeEnd y),image.grade _⟩).val = image.map (U.act y) := by
  letI := modR h (X F)
  letI := finR h (X F)
  change Y.G.mul (Y.G.mul (image.map (represented U).symm.toLinearMap)
    (image.map (probeEnd y))) (image.map (represented U).toLinearMap) = _
  rw [image.comp,image.comp]
  congr 1
  exact LinearMap.ext fun x => (commuting y U ((represented U).symm x)).trans
    (congrArg (U.act y) ((represented U).apply_symm_apply x))

#print axioms probeEnd_mk
#print axioms commuting
#print axioms conjugate

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
