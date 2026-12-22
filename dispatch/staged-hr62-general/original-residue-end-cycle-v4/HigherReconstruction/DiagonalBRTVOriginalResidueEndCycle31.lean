import HigherReconstruction.DiagonalBRTVInputs
import HigherReconstruction.DiagonalBRTVKernel

/-!
On the original residue mark, every ordinary endomorphism is a scalar.
Its genuinely degree-zero closed representative in the exact original
S is the corresponding scalar multiple of that label's own identity.
The projection's existing unital and k-linear laws identify its class.
This does not choose images of arrows to other labels.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries
open DiagonalClasses (cycles cls)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)

local notation "κ" => R ⧸ IsLocalRing.maximalIdeal R
local notation "K₀" => Coh.residue R

private theorem residueMark_scalar_one31 (a : k) :
    algebraMap k κ a = (algebraMap k R a) • (1 : κ) := by
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (algebraMap k R a) =
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) ((algebraMap k R a) * 1)
  rw [mul_one]

def originalResidueEndCoeff31 (f : (K₀).M →ₗ[R] (K₀).M) : k :=
  s.residueIso h (f (1 : κ))

omit [Fintype I] in
theorem originalResidueEnd_scalar31 (f : (K₀).M →ₗ[R] (K₀).M) :
    f = (algebraMap k R (originalResidueEndCoeff31 s h f)) •
      (LinearMap.id : (K₀).M →ₗ[R] (K₀).M) := by
  let c := originalResidueEndCoeff31 s h f
  have hc : (algebraMap k κ c) = f (1 : κ) := by
    apply (s.residueIso h).injective
    exact (s.residueIso h).commutes c
  have h1 : f (1 : κ) = (algebraMap k R c) • (1 : κ) :=
    hc.symm.trans (residueMark_scalar_one31 (R:=R) c)
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha⟩ := s.quotient_onto h (show κ from x)
  have hx : (algebraMap k R a) • (1 : κ) = x :=
    (residueMark_scalar_one31 (R:=R) a).symm.trans ha
  change f x = (algebraMap k R c) • x
  rw [← hx, map_smul, h1]
  exact smul_comm (algebraMap k R a) (algebraMap k R c) (1 : κ)

omit [Fintype I] in
theorem originalResidueEndCoeff_scalar31 (a : k) :
    originalResidueEndCoeff31 s h
      ((algebraMap k R a) • (LinearMap.id : (K₀).M →ₗ[R] (K₀).M)) = a := by
  change s.residueIso h ((algebraMap k R a) • (1 : κ)) = a
  rw [← residueMark_scalar_one31 (R:=R) a]
  exact (s.residueIso h).commutes a

variable (S : Singularity k R)
local notation "a₀" => S.coh.atModule K₀
local notation "D₀" => S.model.dg.hom a₀ a₀

def originalResidueEndCycle31 (f : (K₀).M →ₗ[R] (K₀).M) : cycles (D₀) 0 :=
  ⟨originalResidueEndCoeff31 s h f • S.model.dg.id a₀,
    by
      change (D₀).d 0 (originalResidueEndCoeff31 s h f • S.model.dg.id a₀) = 0
      rw [map_smul, S.model.dg.closed, smul_zero]⟩

omit [Fintype I] in
theorem originalResidueEnd_class31 (f : (K₀).M →ₗ[R] (K₀).M) :
    cls (D₀) 0 (originalResidueEndCycle31 s h S f) = S.coh.fromMap (M:=K₀) (N:=K₀) f := by
  let c := originalResidueEndCoeff31 s h f
  let z : cycles (D₀) 0 := ⟨S.model.dg.id a₀,S.model.dg.closed a₀⟩
  have hz : originalResidueEndCycle31 s h S f = c • z := Subtype.ext rfl
  calc
    _ = c • S.model.dg.ident a₀ := by
      rw [hz]
      exact map_smul (cls (D₀) 0) c z
    _ = S.coh.fromMap (M:=K₀) (N:=K₀)
          ((algebraMap k R c) • (LinearMap.id : (K₀).M →ₗ[R] (K₀).M)) :=
      ((S.coh.scalar (M:=K₀) (N:=K₀) c (LinearMap.id : (K₀).M →ₗ[R] (K₀).M)).trans
        (congrArg (fun x => c • x) (S.coh.one K₀))).symm
    _ = _ :=
      congrArg (S.coh.fromMap (M:=K₀) (N:=K₀)) (originalResidueEnd_scalar31 s h f).symm

#print axioms originalResidueEnd_scalar31
#print axioms originalResidueEndCoeff_scalar31
#print axioms originalResidueEndCycle31
#print axioms originalResidueEnd_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
