import HigherReconstruction.DiagonalBRTVNativeFreeCoverStalkShiftedRoof31
import HigherReconstruction.DiagonalBRTVNativeFreeCoverKernelWeakCons31

/-! Follow a given actual weakly regular list of the base in its stored
tail-first order. At each step, the first-derived shifted roof and the
weak-cons proof use the same chosen finite-free epimorphism and kernel.
The resulting isomorphism is in the original second quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
open FiniteQuotient.Recognition.Periodic
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem actualNativeFreeCoverShiftedWeakSeries31 (l : List R) (hR : Depth.Weak R l)
    (M : Coh R) (r : ℤ) :
    ∃ K : Coh R, Depth.Weak K.M l ∧
      Nonempty ((qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) r)) ≅
        (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object K) (r + (l.length : ℤ))))) := by
  induction l generalizing M r with
  | nil =>
    let G : ℤ → SecondDerived31 R :=
      fun j => (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) j))
    have e : r = r + (([] : List R).length : ℤ) := by simp
    exact ⟨M, trivial, ⟨eqToIso (congrArg G e)⟩⟩
  | cons y l ih =>
    have hl : Depth.Weak R l := by
      rw [Depth.Weak] at hR
      exact hR.1
    obtain ⟨K,hK,⟨e⟩⟩ := ih hl M r
    letI : Module.Finite R K.M := K.finite
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' R K.M
    let N := actualNativeFreeCoverKernel31 K p
    have hN : Depth.Weak N.M (y :: l) :=
      actualNativeFreeCoverKernelWeakCons31 K p hp y l hK hR
    let f := actualNativeFreeCoverStalkShiftStepQPerfIso31 K p hp (r + (l.length : ℤ))
    let G : ℤ → SecondDerived31 R :=
      fun j => (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object N) j))
    have eIndex : (r + (l.length : ℤ)) + 1 = r + ((y :: l).length : ℤ) := by
      simp [add_assoc]
    exact ⟨N,hN,⟨e ≪≫ f ≪≫ eqToIso (congrArg G eIndex)⟩⟩

#print axioms actualNativeFreeCoverShiftedWeakSeries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
