import HigherReconstruction.HHDGPresentation
import HigherReconstruction.HHBarHZero

/-!
# The same π presents both versions of H⁰(Λ)

The inverse image of the zero ideal for the algebra projection is the
cycle-wise criterion needed for left multiplication on Hⁱ. In particular
no separate presentation hypothesis is needed for a chosen minimal
cohomological model. The comparison sends every degree-zero cycle to
its literal class in the two-sided ideal quotient.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap HHArityCone
noncomputable section
universe u
variable {k A B R Λ : Type u} [Field k] [Ring R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Λ)

theorem presents_iff_algebra : Presents P ↔ Function.Bijective P.projectHZero := by
  constructor
  · intro q
    constructor
    · apply (injective_iff_map_eq_zero P.projectHZero).mpr
      intro z hz
      obtain ⟨x,rfl⟩ := P.classZero_surjective z
      exact (P.classZero_boundary x).mpr (q.ker ⟨x.val,x.property⟩ hz)
    · intro r
      obtain ⟨x,hx⟩ := q.surj r
      exact ⟨P.classZero ⟨x.val,x.property⟩,hx⟩
  · rintro ⟨inj,surj⟩
    constructor
    · intro r
      obtain ⟨z,hz⟩ := surj r
      obtain ⟨x,rfl⟩ := P.classZero_surjective z
      exact ⟨⟨x.val,x.property⟩,hz⟩
    · intro x hx
      let a : P.degreeZero := ⟨x.val,x.property⟩
      exact (P.classZero_boundary a).mp (inj (hx.trans (map_zero P.projectHZero).symm))

theorem presents_minimal (a : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N a.amap)))
    (coordinates : Function.Bijective M.zeroCoordinates) : Presents P :=
  (presents_iff_algebra P).mpr (P.hZeroEquiv a hm qi coordinates).bijective

namespace Presents
variable {P} (q : Presents P)

def algebraZero : P.HZero ≃ₐ[k] R :=
  AlgEquiv.ofBijective P.projectHZero ((presents_iff_algebra P).mp q)

def cohomToAlgebra : Cohom P 0 ≃ₗ[k] P.HZero :=
  (LinearEquiv.ofBijective (πH P) ((presents_iff P).mp q)).trans
    q.algebraZero.toLinearEquiv.symm

theorem cohomToAlgebra_apply (z : cycles P 0) :
    q.cohomToAlgebra (cls P 0 z) = P.classZero ⟨z.val,z.property.1⟩ := by
  apply q.algebraZero.injective
  exact q.algebraZero.apply_symm_apply (P.π z.val)

theorem cohomToAlgebra_mul (z : cycles P 0) (i : ℤ) (x : Cohom P i) :
    letI := q.leftModule i
    P.projectHZero (q.cohomToAlgebra (cls P 0 z)) • x =
      leftCohom P i ⟨z.val,z.property.1⟩ x := by
  rw [q.cohomToAlgebra_apply,P.projectHZero_class]
  exact q.congr i (a:=q.rep _) (b:=⟨z.val,z.property.1⟩) (q.π_rep _) x

end Presents

end
end HigherReconstruction.HHSemi
