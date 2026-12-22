import HigherReconstruction.KICoker

/-! Transport the quotient module along the actual presentation, with its action fixed on generators. -/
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
variable {h} {F : MF S h.w m n} (U : Frame F M)

def frame : F.Coker ≃ₗ[S] M := by
  have a : LinearMap.range F.d₁ = LinearMap.ker U.e.p := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_range,LinearMap.mem_ker,U.e.exactness,U.first]
  exact (Submodule.quotEquivOfEq _ _ a).trans (U.e.p.quotKerEquivOfSurjective U.e.onto)

omit [IsScalarTower S R M] in
theorem frame_proj (x : Fin n → S) : frame U (F.proj x) = U.e.p x := rfl

def represented :
    letI := modR h (X F)
    Fold.cok (X F) ≃ₗ[R] M :=
  descendEquiv h (X F) ((cok F).trans (frame U))

theorem represented_mk (x : (X F).obj.part 0) :
    letI := modR h (X F)
    represented U (Submodule.Quotient.mk x) =
      U.e.p ((finite F).unpackE (basis S n) (basis S m) x) := rfl

#print axioms frame_proj
#print axioms represented
#print axioms represented_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
