import HigherReconstruction.DiagonalBRTVSYStalkRep
import HigherReconstruction.DiagonalBRTVPV

/-!
# Actual stalk arrow and first closed Yoneda representative

The first exterior differential is the normalized bar commutator.
For the first transition we verify the signed differential on all
pure representatives using the genuine twisted Ω_nc rule (8.1).
No claim about the whole SY colimit or its H⁰ quotient is made here.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk

open scoped TensorProduct
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private abbrev intoStageZero (M : Coh R) (x : M.M) : stage k M 0 := x
private abbrev outOfStageZero (M : Coh R) (x : stage k M 0) : M.M := x

/-- Multiplication by r on the same restricted carrier, obtained by
restricting the actual R-linear multiplication map. -/
def action (M : Coh R) : R →ₗ[k] Row k M M 0 where
  toFun r := atZero k (M:=M) (N:=M) (LinearMap.lsmul R M.M r)
  map_add' r s := by
    change atZero k (M:=M) (N:=M) (LinearMap.lsmul R M.M (r + s)) =
      atZero k (M:=M) (N:=M) (LinearMap.lsmul R M.M r) +
      atZero k (M:=M) (N:=M) (LinearMap.lsmul R M.M s)
    rw [(LinearMap.lsmul R M.M).map_add r s, (atZero k (M:=M) (N:=M)).map_add]
  map_smul' a r := by
    change atZero k (M:=M) (N:=M) (LinearMap.lsmul R M.M (a • r)) =
      a • atZero k (M:=M) (N:=M) (LinearMap.lsmul R M.M r)
    have ar : (a • r : R) = (algebraMap k R a) • r := Algebra.smul_def a r
    rw [ar]
    exact (congrArg (atZero k (M:=M) (N:=M))
      ((LinearMap.lsmul R M.M).map_smul (algebraMap k R a) r)).trans
      (atZero_scalar k (M:=M) (N:=M) a (LinearMap.lsmul R M.M r))

/-- The signed raw first bar coface on a stalk map:
    f(r x) - r f(x), exactly §7.1 at n=|f|=0. -/
def rawFace (g : Row k M N 0) : R →ₗ[k] Row k M N 0 where
  toFun r := g.comp (action k M r) - (action k N r).comp g
  map_add' r s := by
    change g.comp (action k M (r+s)) - (action k N (r+s)).comp g =
      (g.comp (action k M r) - (action k N r).comp g) +
      (g.comp (action k M s) - (action k N s).comp g)
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' a r := by
    change g.comp (action k M (a • r)) - (action k N (a • r)).comp g =
      a • (g.comp (action k M r) - (action k N r).comp g)
    simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]

theorem rawFace_unit (g : Row k M N 0) (a : k) :
    rawFace k g (algebraMap k R a) = 0 := by
  apply LinearMap.ext
  intro x
  change g (a • x) - a • g x = 0
  rw [map_smul, sub_self]

/-- Normalize the left letter, without selecting a representative or
assuming any naturality of an unrelated projection. -/
def face (g : Row k M N 0) : stage k M 1 →ₗ[k] stage k N 0 :=
  TensorProduct.lift ((LinearMap.range (Algebra.linearMap k R)).liftQ (rawFace k g) (by
    intro r hr
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hr
    exact LinearMap.mem_ker.mpr (rawFace_unit k g a)))

theorem face_pure (g : Row k M N 0) (r : R) (x : M.M) :
    face k g (letter k r ⊗ₜ[k] intoStageZero k M x) =
      g (intoStageZero k M (r • x)) -
      intoStageZero k N (r • outOfStageZero k N (g (intoStageZero k M x))) := rfl

/-- The actual module map is already closed before applying any transition. -/
theorem first_closed (f : M.M →ₗ[R] N.M) : face k (atZero k (M:=M) (N:=N) f) = 0 := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
  intro a x
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
  change face k (atZero k (M:=M) (N:=N) f) (letter k r ⊗ₜ[k] x) = 0
  rw [face_pure k (M:=M) (N:=N) (atZero k (M:=M) (N:=N) f) r (outOfStageZero k M x)]
  change f (r • outOfStageZero k M x) - r • f (outOfStageZero k M x) = 0
  exact sub_eq_zero.mpr (f.map_smul r (outOfStageZero k M x))

/-- The twisted target action of (8.1), here on a pure representative.
The formula is not the naive multiplication on the first quotient factor. -/
def omegaOnPure (N : Coh R) (r a : R) (x : N.M) : stage k N 1 :=
  letter k (r*a) ⊗ₜ[k] intoStageZero k N x -
    letter k r ⊗ₜ[k] intoStageZero k N (a • x)

/-- The length-2 signed exterior differential of the actual length-1
transition cochain vanishes on all representatives. The first term
uses (8.1), the center term the product, the last the source action. -/
theorem first_transition_closed_pure (f : M.M →ₗ[R] N.M) (r a : R) (x : M.M) :
    -omegaOnPure k N r a (f x) +
        atStage k (M:=M) (N:=N) 1 f (letter k (r*a) ⊗ₜ[k] intoStageZero k M x) -
        atStage k (M:=M) (N:=N) 1 f
          (letter k r ⊗ₜ[k] intoStageZero k M (a • x)) = 0 := by
  unfold omegaOnPure
  rw [first_pure k (M:=M) (N:=N) f (r*a) x,
    first_pure k (M:=M) (N:=N) f r (a • x), f.map_smul a x]
  let u : stage k N 1 := letter k (r*a) ⊗ₜ[k] intoStageZero k N (f x)
  let v : stage k N 1 := letter k r ⊗ₜ[k] intoStageZero k N (a • f x)
  change -(u - v) + u - v = 0
  abel

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

/-- The one designated PV augmentation has this actual closed normalized
Yoneda representative before quotient or cohomology. -/
theorem augmentation_closed (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    face k (atZero k (M:=s.cokernel (point hb)) (N:=Coh.residue R)
      (s.comparison h hb)) = 0 :=
  first_closed k (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb)

#print axioms rawFace_unit
#print axioms face_pure
#print axioms first_closed
#print axioms first_transition_closed_pure
#print axioms augmentation_closed

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
end
