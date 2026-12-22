import HigherReconstruction.DiagonalBRTVNativeFreeCoverShiftedWeakSeries31
import HigherReconstruction.GMSummand

/-! An actual base regular list of length d supplies d genuine
finite-free syzygy steps of the chosen coherent stalk. The final
kernel has the same depth condition (or is zero) and the same
second-quotient class at the stated shifted degree. This does not
supply a base-depth proof or remove the last shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
open FiniteQuotient.Recognition.Periodic
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem actualNativeFreeCoverShiftToDepth31 (d : ℕ) (hBase : Depth.AtLeast R R d)
    (M : Coh R) (r : ℤ) :
    ∃ K : Coh R, (Subsingleton K.M ∨ Depth.AtLeast R K.M d) ∧
      Nonempty ((qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) r)) ≅
        (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object K) (r + (d : ℤ))))) := by
  obtain ⟨l,hl,hmax,hr⟩ := hBase
  obtain ⟨K,hK,⟨e⟩⟩ := actualNativeFreeCoverShiftedWeakSeries31 l hr.1 M r
  have hdepth : Subsingleton K.M ∨ Depth.AtLeast R K.M d := by
    rcases subsingleton_or_nontrivial K.M with h0 | hn
    · exact Or.inl h0
    · letI : Nontrivial K.M := hn
      letI : Module.Finite R K.M := K.finite
      exact Or.inr ⟨l,hl,hmax,Depth.Trace.regular_of_weak hmax hK⟩
  rw [hl] at e
  exact ⟨K,hdepth,⟨e⟩⟩

#print axioms actualNativeFreeCoverShiftToDepth31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
