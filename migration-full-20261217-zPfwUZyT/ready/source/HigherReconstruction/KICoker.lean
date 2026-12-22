import HigherReconstruction.KHPoint
import HigherReconstruction.GSFrame

/-! The literal odd-to-even cokernel, over precisely the hypersurface quotient S→R. -/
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
variable {N : Type u} [AddCommGroup N] [Module S N]

def act (r : R) (x : N) : N := (h.onto r).choose • x

theorem act_eq (a : ∀ x : N, h.w • x = 0) (s : S) (x : N) :
    act h (algebraMap S R s) x = s • x := by
  obtain ⟨y,e⟩ := (h.zero ((h.onto (algebraMap S R s)).choose - s)).mp
    (by rw [map_sub,(h.onto _).choose_spec,sub_self])
  unfold act
  rw [← sub_eq_zero,← sub_smul,← e,mul_comm,mul_smul,a,smul_zero]

def descend (a : ∀ x : N, h.w • x = 0) : Module R N where
  smul := act h
  one_smul x := by
    change act h 1 x = x
    rw [← map_one (algebraMap S R),act_eq h a,one_smul]
  mul_smul r t x := by
    obtain ⟨q,rfl⟩ := h.onto r
    obtain ⟨z,rfl⟩ := h.onto t
    change act h (algebraMap S R q * algebraMap S R z) x =
      act h (algebraMap S R q) (act h (algebraMap S R z) x)
    rw [← map_mul,act_eq h a,act_eq h a,act_eq h a,mul_smul]
  smul_zero r := smul_zero ((h.onto r).choose)
  smul_add r x y := smul_add ((h.onto r).choose) x y
  zero_smul x := by
    change act h 0 x = 0
    rw [← map_zero (algebraMap S R),act_eq h a,zero_smul]
  add_smul r t x := by
    obtain ⟨q,rfl⟩ := h.onto r
    obtain ⟨z,rfl⟩ := h.onto t
    change act h (algebraMap S R q + algebraMap S R z) x =
      act h (algebraMap S R q) x + act h (algebraMap S R z) x
    rw [← map_add,act_eq h a,act_eq h a,act_eq h a,add_smul]

variable (U : Probe S (AddMonoidAlgebra.single 1 h.w))

abbrev modR := descend h (Fold.killed U)

def finR : letI := modR h U; Module.Finite R (Fold.cok U) := by
  letI := modR h U
  letI := Fold.cok_finite U
  letI : IsScalarTower S R (Fold.cok U) :=
    IsScalarTower.of_algebraMap_smul (act_eq h (Fold.killed U))
  exact Module.Finite.of_restrictScalars_finite S R (Fold.cok U)

def descendEquiv (e : Fold.cok U ≃ₗ[S] M) :
    letI := modR h U; Fold.cok U ≃ₗ[R] M := by
  letI := modR h U
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro r x
  obtain ⟨s,rfl⟩ := h.onto r
  change e (act h (algebraMap S R s) x) = algebraMap S R s • e x
  rw [act_eq h (Fold.killed U),map_smul,IsScalarTower.algebraMap_smul]

#print axioms descend
#print axioms finR
#print axioms descendEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
