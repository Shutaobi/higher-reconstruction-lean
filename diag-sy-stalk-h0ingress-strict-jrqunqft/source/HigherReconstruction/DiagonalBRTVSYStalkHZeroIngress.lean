import HigherReconstruction.DiagonalBRTVSYStalkClosedSmall
import HigherReconstruction.DiagonalCohomology

/-!
# The normalized finite-stalk cohomology ingress

The chart uses Chen–Wang §7.1 and the signed transition (9.1).
The last construction maps the actual closed stalk representative
through a supplied normalized chain square, and takes the actual
kernel/image quotient. Constructing the full singular model and its
comparison to the selected quotient is separate.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk

open scoped TensorProduct
open DiagonalTower (Cochain)
open DiagonalClasses (H cycles cls)

universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

abbrev FaceOne (M N : Coh R) := stage k M 1 →ₗ[k] stage k N 0

private theorem face_pure_action (g : Row k M N 0) (r : R) (x : stage k M 0) :
    face k g (letter k r ⊗ₜ[k] x) =
      g (action k M r x) - action k N r (g x) := rfl

/-- The actual normalized degree-zero differential, linear in the
cochain, not just in the reduced input letter. -/
def outgoingZero : Row k M N 0 →ₗ[k] FaceOne k M N where
  toFun := face k
  map_add' g h := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
    intro a x
    obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
    change face k (g+h) (letter k r ⊗ₜ[k] x) =
      face k g (letter k r ⊗ₜ[k] x) + face k h (letter k r ⊗ₜ[k] x)
    rw [face_pure_action k (g+h) r x, face_pure_action k g r x, face_pure_action k h r x]
    simp only [LinearMap.add_apply, map_add]
    abel
  map_smul' c g := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
    intro a x
    obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
    change face k (c • g) (letter k r ⊗ₜ[k] x) = c • face k g (letter k r ⊗ₜ[k] x)
    rw [face_pure_action k (c • g) r x, face_pure_action k g r x]
    change c • g (action k M r x) - action k N r (c • g x) =
      c • (g (action k M r x) - action k N r (g x))
    rw [(action k N r).map_smul c (g x), smul_sub]

/-- The next-stage transition on cochains of total degree +1 is
negative left tensor, in contrast to the degree-zero transition. -/
def signedOneTransition : FaceOne k M N →ₗ[k] (stage k M 2 →ₗ[k] stage k N 1) :=
  -(LinearMap.lTensorHom (Reduced k R))

/-- Direct signed comparison for actual two-letter inputs, for every
stage-zero row. The left side is the §7.1 exterior coface after the
literal degree-zero transition, with the true twisted action (8.1).
The right side is the signed degree-one transition of the first
coface. This does not assume closedness of g. -/
theorem first_chain_square_pure (g : Row k M N 0)
    (r a : R) (x : stage k M 0) :
    -omegaOnPure k N r a (show N.M from g x) +
      transition k (M:=M) (N:=N) 0 g (letter k (r*a) ⊗ₜ[k] x) -
      transition k (M:=M) (N:=N) 0 g (letter k r ⊗ₜ[k] (action k M a x)) =
    signedOneTransition k (M:=M) (N:=N) (outgoingZero k (M:=M) (N:=N) g)
      (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) := by
  let u : stage k N 1 := letter k (r*a) ⊗ₜ[k] g x
  let v : stage k N 1 := letter k r ⊗ₜ[k] action k N a (g x)
  let w : stage k N 1 := letter k r ⊗ₜ[k] g (action k M a x)
  change -(u - v) + u - w = -(letter k r ⊗ₜ[k] face k g (letter k a ⊗ₜ[k] x))
  rw [face_pure_action k g a x, TensorProduct.tmul_sub]
  change -(u - v) + u - w = -(w - v)
  abel

/-- The cycle, not an assumed closed row, comes from the actual ordinary
module map using the normalized commutator proof. -/
def actualCycleZero (f : M.M →ₗ[R] N.M) :
    LinearMap.ker (outgoingZero k (M:=M) (N:=N)) :=
  ⟨atZero k (M:=M) (N:=N) f, LinearMap.mem_ker.mpr (first_closed k f)⟩

section Class

variable (C : Cochain.{u,v} k)
variable (j₀ : Row k M N 0 →ₗ[k] C.X 0)
variable (j₁ : FaceOne k M N →ₗ[k] C.X (0+1))
variable (square : ∀ g, C.d 0 (j₀ g) = j₁ (outgoingZero k g))

/-- Send the specified actual stalk cycle along a normalized chain
square. The intended square is the stage-zero map into the genuine
Chen–Wang colimit, where d([g;0]) = [d(g);0]. -/
def cycleAfterStageZero (f : M.M →ₗ[R] N.M) : cycles C 0 := by
  let z := actualCycleZero k (M:=M) (N:=N) f
  refine ⟨j₀ z.val, LinearMap.mem_ker.mpr ?_⟩
  rw [square, LinearMap.mem_ker.mp z.property, map_zero]

theorem cycleAfterStageZero_val (f : M.M →ₗ[R] N.M) :
    (cycleAfterStageZero k C j₀ j₁ square f).val = j₀ (atZero k f) := rfl

/-- The genuine degree-zero kernel/image quotient of C, with the
representative fixed before any choice of roof. -/
def classAfterStageZero (f : M.M →ₗ[R] N.M) : H C 0 :=
  cls C 0 (cycleAfterStageZero k C j₀ j₁ square f)

end Class

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

/-- Specialization to the fixed original augmentation, not to any
chosen isomorphism with the residue object. -/
def augmentationClass (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
    (C : Cochain.{u,v} k)
    (j₀ : Row k (s.cokernel (point hb)) (Coh.residue R) 0 →ₗ[k] C.X 0)
    (j₁ : FaceOne k (s.cokernel (point hb)) (Coh.residue R) →ₗ[k] C.X (0+1))
    (square : ∀ g, C.d 0 (j₀ g) = j₁ (outgoingZero k g)) : H C 0 :=
  classAfterStageZero k C j₀ j₁ square (s.comparison h hb)

#print axioms outgoingZero
#print axioms first_chain_square_pure
#print axioms actualCycleZero
#print axioms cycleAfterStageZero_val
#print axioms classAfterStageZero
#print axioms augmentationClass

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
end
