import HigherReconstruction.D5GeoLocalize

/-!
# Extending the endomorphism map on R_c

Only reflexivity of the source is used. A direct summand of the
source has no dy-torsion, hence neither does its endomorphism algebra.
In particular the proof does not ask separately for reflexivity
of the endomorphism algebra or for a Hartogs comparison.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


namespace RegularPair
variable {R Γ T : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
  [AddCommGroup T] [Module R T]
  [Module.IsReflexive R Γ] {a b : R} (h : RegularPair a b)
  (j : T →ₗ[R] Γ) (hj : Function.Injective j)
include h hj

theorem cancel_end (n : ℕ) :
    Function.Injective (fun x : Module.End R T => a^n • x) := by
  intro x y e
  apply LinearMap.ext
  intro t
  apply hj
  apply h.smul_cancel n
  change a^n • j (x t) = a^n • j (y t)
  rw [← map_smul j,← map_smul j]
  exact congrArg j (DFunLike.congr_fun e t)

theorem push_bijective (u : Γ →ₐ[R] Module.End R T)
    (ha : Function.Bijective (localized a u.toLinearMap))
    (hb : Function.Surjective (localized b u.toLinearMap)) :
    Function.Bijective u :=
  h.extend ha hb (h.cancel_end j hj)

end RegularPair

namespace Local
open Singular Section RegularPair

variable {K : Type*} [Field K] [CharZero K] (c : K)

def readSection : BaseRing c →+* O K :=
  Ideal.Quotient.lift (equation c) (singSection c) (by
    change equation c ≤ RingHom.ker _
    rw [equation,Ideal.span_singleton_le_iff_mem]
    exact section_H_zero c)

theorem read_y : readSection c (dy c) = 0 := section_y c
theorem read_z : readSection c (dz c) = 0 := section_z c

variable {Γ T : Type*} [Ring Γ] [Algebra (BaseRing c) Γ] [AddCommGroup T]
  [Module (BaseRing c) T]
  (u : Γ →ₐ[BaseRing c] Module.End (BaseRing c) T)

/-- Bijectivity on D(a) whenever a vanishes on the singular section. -/
def OffSection : Prop :=
  ∀ a, readSection c a = 0 → Function.Bijective (localized a u.toLinearMap)

variable [Module.IsReflexive (BaseRing c) Γ]
  (j : T →ₗ[BaseRing c] Γ) (hj : Function.Injective j) (off : OffSection c u)

include hj off in
theorem push_bijective : Function.Bijective u :=
  (pair c).push_bijective j hj u (off _ (read_y c)) (off _ (read_z c)).2

def endEquiv (j : T →ₗ[BaseRing c] Γ) (hj : Function.Injective j) (off : OffSection c u) :
    Γ ≃ₐ[BaseRing c] Module.End (BaseRing c) T :=
  AlgEquiv.ofBijective u (push_bijective c u j hj off)

theorem endEquiv_apply (x : Γ) : endEquiv c u j hj off x = u x := rfl

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
