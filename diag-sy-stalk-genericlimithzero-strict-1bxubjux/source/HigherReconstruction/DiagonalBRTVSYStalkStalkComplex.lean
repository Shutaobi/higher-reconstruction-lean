import HigherReconstruction.DiagonalBRTVSYStalkGenericLimitHZero

/-!
# The actual ordinary single-degree chain map

Use the existing integer-indexed R-linear Cochain model. The same
ordinary R-linear map is its degree-zero component and the input to
the existing stage-zero singular Yoneda class. No quotient comparison
or equivalence is claimed here.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkComplex

open DiagonalTower (Cochain Chain)
open DiagonalClasses (H)

universe u
variable {R : Type u} [CommRing R]

abbrev Term (M : Coh R) : ℤ → Type u
  | .ofNat 0 => M.M
  | _ => Fin 0 → R

instance groupAt (M : Coh R) (z : ℤ) : AddCommGroup (Term M z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact M.group
      | succ n => exact inferInstanceAs (AddCommGroup (Fin 0 → R))
  | negSucc n => exact inferInstanceAs (AddCommGroup (Fin 0 → R))

instance moduleAt (M : Coh R) (z : ℤ) : Module R (Term M z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact M.mod
      | succ n => exact inferInstanceAs (Module R (Fin 0 → R))
  | negSucc n => exact inferInstanceAs (Module R (Fin 0 → R))

def single (M : Coh R) : Cochain.{u,u} R where
  X := Term M
  d := fun _ => 0
  dd := by intro z x; simp only [LinearMap.zero_apply]

omit [CommRing R] in
private theorem zeroTerm_subsingleton : Subsingleton (Fin 0 → R) :=
  ⟨fun _ _ => funext (fun i => Fin.elim0 i)⟩

theorem nonzero_degree_trivial (M : Coh R) (z : ℤ) (hz : z ≠ 0) :
    Subsingleton ((single M).X z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact (hz rfl).elim
      | succ n => exact zeroTerm_subsingleton
  | negSucc n => exact zeroTerm_subsingleton

def morphism {M N : Coh R} (f : M.M →ₗ[R] N.M) : Chain (single M) (single N) where
  app
    | .ofNat 0 => f
    | _ => 0
  comm n x := by
    simp only [single, LinearMap.zero_apply, map_zero]

theorem morphism_zero {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    (morphism f).app 0 = f := rfl

theorem morphism_comp_app {M N T : Coh R} (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M)
    (z : ℤ) :
    (morphism (g.comp f)).app z = ((morphism g).app z).comp ((morphism f).app z) := by
  by_cases hz : z = 0
  · subst z
    rfl
  · apply LinearMap.ext
    intro x
    letI : Subsingleton ((single T).X z) := nonzero_degree_trivial T z hz
    exact Subsingleton.elim _ _

section Field

variable (k : Type u) [Field k] [Algebra k R] {M N : Coh R}

def thetaZero (a : Chain (single M) (single N)) : Row k M N 0 :=
  atZero k (M:=M) (N:=N) (a.app 0)

theorem thetaZero_morphism (f : M.M →ₗ[R] N.M) :
    thetaZero k (morphism f) = atZero k (M:=M) (N:=N) f := rfl

def thetaClass (a : Chain (single M) (single N)) :
    H (GenericLimitHZero.cochainWindow k M N) 0 :=
  GenericLimitHZero.classOf k M N (a.app 0)

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

def selectedChain (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    Chain (single (s.cokernel (point hb))) (single (Coh.residue R)) :=
  morphism (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb)

theorem selected_chain_class (s : Fibre k R F)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b) :
    thetaClass k (selectedChain k s h hb) = GenericLimitHZero.selectedAugmentation k s h hb :=
  (GenericLimitHZero.selectedAugmentation_actual k s h hb).symm

end Field

#print axioms nonzero_degree_trivial
#print axioms morphism_zero
#print axioms morphism_comp_app
#print axioms thetaZero_morphism
#print axioms selected_chain_class

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkComplex
end
