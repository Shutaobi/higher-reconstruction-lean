import HigherReconstruction.HHDGLeftModule
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The H⁰ identification is exactly the one induced by π

Equivalence of the cycle-wise presentation used for lifts and the
ordinary cohomological statement is checked in both directions. The
same π is R-linear for the constructed left action.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap BarCoderivation BarDesuspension
noncomputable section
universe u
variable {k A R Λ : Type u} [Field k] [Ring R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  {N : Model k A R} (P : DGSide N Λ)


def πH : Cohom P 0 →ₗ[k] R :=
  (LinearMap.range (boundary P 0)).liftQ
    (P.π.toLinearMap.comp (cycles P 0).subtype) (by
      rintro _ ⟨x,rfl⟩
      exact P.π_dQ x.val)

theorem πH_apply (x : cycles P 0) : πH P (cls P 0 x) = P.π x.val := rfl

def degreeZero (x : P.weight 0) : cycles P 0 := ⟨x.val,x.property,dQ_zero P x.property⟩

theorem presents_iff : Presents P ↔ Function.Bijective (πH P) := by
  constructor
  · intro q
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨x,rfl⟩ := cls_surjective P 0 z
      rw [πH_apply] at hz
      rw [cls_zero]
      exact q.ker ⟨x.val,x.property.1⟩ hz
    · intro r
      obtain ⟨a,ha⟩ := q.surj r
      exact ⟨cls P 0 (degreeZero P a),ha⟩
  · rintro ⟨inj,surj⟩
    constructor
    · intro r
      obtain ⟨z,hz⟩ := surj r
      obtain ⟨x,rfl⟩ := cls_surjective P 0 z
      exact ⟨⟨x.val,x.property.1⟩,hz⟩
    · intro x hx
      have h : cls P 0 (degreeZero P x) = 0 := by
        apply inj
        rw [πH_apply,map_zero]
        exact hx
      obtain ⟨y,hy,he⟩ := (cls_zero P (i:=0) (degreeZero P x)).mp h
      exact ⟨y, by simpa only [zero_sub] using hy, he⟩

namespace Presents
variable {P} (q : Presents P)

def πLeft : q.Graded 0 →ₗ[R] R where
  toFun := πH P
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨z,rfl⟩ := cls_surjective P 0 x
    change πH P (leftCohom P 0 (q.rep r) (cls P 0 z)) = r * πH P (cls P 0 z)
    rw [left_apply,πH_apply,πH_apply]
    change P.π ((q.rep r).val * z.val) = _
    rw [map_mul,π_rep]

def equivZero : q.Graded 0 ≃ₗ[R] R :=
  LinearEquiv.ofBijective q.πLeft ((presents_iff P).mp q)

theorem finite_nonnegative (i : ℤ) (hi : 0 ≤ i) : Module.Finite R (q.Graded i) := by
  rcases eq_or_lt_of_le hi with rfl|e
  · exact Module.Finite.equiv q.equivZero.symm
  · haveI := cohom_nonpositive P e
    infer_instance

end Presents

end
end HigherReconstruction.HHSemi
