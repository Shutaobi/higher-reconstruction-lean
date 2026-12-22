import D5GeoActualCartanFibreRationalPoint
import Mathlib.Tactic.FinCases

/-! The residue-field compatibility supplied by Nullstellensatz over an
algebraically closed field determines a rational triple on the actual
hypersurface; it does not supply the triple or its maximal ideal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

def ActualCartanClosedResidue (b : Vec K) (p : Ideal (ActualCartanFibreRing b)) : Prop :=
  ∃ e : (ActualCartanFibreRing b ⧸ p) ≃+* K,
    ∀ a : K, e (Ideal.Quotient.mk p (Ideal.Quotient.mk (ActualCartanFibreIdeal b) (MvPolynomial.C a))) = a

theorem actualCartanFibrePointRead_from_residue (b : Vec K) (p : Ideal (ActualCartanFibreRing b))
    (h : ActualCartanClosedResidue b p) :
    ∃ x y z : K, ∃ he : MvPolynomial.eval (actualCartanFibrePoint x y z)
      (ActualCartanFibrePolynomial b) = 0, RingHom.ker (actualCartanFibrePointRead b x y z he) = p := by
  obtain ⟨e, hC⟩ := h
  let f : ActualCartanFibreRing b →+* K := e.toRingHom.comp (Ideal.Quotient.mk p)
  let v : MvPolynomial (Fin 3) K →+* K := f.comp (Ideal.Quotient.mk (ActualCartanFibreIdeal b))
  let x : K := v (MvPolynomial.X 0)
  let y : K := v (MvPolynomial.X 1)
  let z : K := v (MvPolynomial.X 2)
  have hv : v = MvPolynomial.eval (actualCartanFibrePoint x y z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (hC a).trans (MvPolynomial.eval_C a).symm
    · intro j
      rw [MvPolynomial.eval_X]
      fin_cases j <;> rfl
  have he : MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) = 0 := by
    rw [← hv]
    have hH : ActualCartanFibrePolynomial b ∈ ActualCartanFibreIdeal b := Ideal.subset_span (by simp)
    have hz : Ideal.Quotient.mk (ActualCartanFibreIdeal b) (ActualCartanFibrePolynomial b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hH
    change f (Ideal.Quotient.mk (ActualCartanFibreIdeal b) (ActualCartanFibrePolynomial b)) = 0
    rw [hz, map_zero]
  have hf : actualCartanFibrePointRead b x y z he = f := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    change actualCartanFibrePointRead b x y z he (Ideal.Quotient.mk (ActualCartanFibreIdeal b) a) = v a
    exact (actualCartanFibrePointRead_mk b x y z he a).trans
      (congrArg (fun g : MvPolynomial (Fin 3) K →+* K => g a) hv).symm
  refine ⟨x, y, z, he, ?_⟩
  rw [hf]
  ext a
  rw [RingHom.mem_ker]
  change e (Ideal.Quotient.mk p a) = 0 ↔ a ∈ p
  constructor
  · intro ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (ha.trans (map_zero e).symm))
  · intro ha
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

#print axioms actualCartanFibrePointRead_from_residue
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
