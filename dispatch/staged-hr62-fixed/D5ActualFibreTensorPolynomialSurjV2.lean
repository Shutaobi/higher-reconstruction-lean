import HROriginalKMOriginalArcChartCompletedRings

/-! Geometric fibre of a polynomial chart: if the chosen D-polynomial
values generate the actual A over D→S, then the same named values
generate the tensor F⊗[S]A over F. No flatness or injectivity is
required of F or of the base change. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u v
variable {σ : Type v}
variable {D S F A : Type u} [CommRing D] [CommRing S] [CommRing F] [CommRing A]
  [Algebra S F] [Algebra S A]
variable (disk : D →+* S) (coords : σ → A)

def actualFibreTensorLeft : F →ₐ[S] F ⊗[S] A := Algebra.TensorProduct.includeLeft
def actualFibreTensorRight : A →ₐ[S] F ⊗[S] A := Algebra.TensorProduct.includeRight

def actualFibreTensorPolynomial :
    MvPolynomial σ F →+* F ⊗[S] A :=
  MvPolynomial.eval₂Hom (actualFibreTensorLeft (S := S) (F := F) (A := A)).toRingHom
    (actualFibreTensorRight (S := S) (F := F) (A := A) ∘ coords)

private theorem actualFibreTensorPolynomial_compare :
    (actualFibreTensorPolynomial (S := S) (F := F) coords).comp
      (MvPolynomial.map ((algebraMap S F).comp disk)) =
    (actualFibreTensorRight (S := S) (F := F) (A := A)).toRingHom.comp
      (MvPolynomial.eval₂Hom ((algebraMap S A).comp disk) coords) := by
  let l : F →ₐ[S] F ⊗[S] A := actualFibreTensorLeft
  let r : A →ₐ[S] F ⊗[S] A := actualFibreTensorRight
  apply MvPolynomial.ringHom_ext
  · intro x
    change MvPolynomial.eval₂Hom l.toRingHom (r ∘ coords)
      ((MvPolynomial.map ((algebraMap S F).comp disk)) (MvPolynomial.C x)) =
        r (MvPolynomial.eval₂Hom ((algebraMap S A).comp disk) coords (MvPolynomial.C x))
    rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    exact (l.commutes (disk x)).trans (r.commutes (disk x)).symm
  · intro j
    change MvPolynomial.eval₂Hom l.toRingHom (r ∘ coords)
      ((MvPolynomial.map ((algebraMap S F).comp disk)) (MvPolynomial.X j)) =
        r (MvPolynomial.eval₂Hom ((algebraMap S A).comp disk) coords (MvPolynomial.X j))
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    rfl

theorem actualFibreTensorPolynomial_surjective
    (generated : Function.Surjective (MvPolynomial.eval₂Hom ((algebraMap S A).comp disk) coords)) :
    Function.Surjective (actualFibreTensorPolynomial (S := S) (F := F) coords) := by
  let l : F →ₐ[S] F ⊗[S] A := actualFibreTensorLeft
  let r : A →ₐ[S] F ⊗[S] A := actualFibreTensorRight
  let φ : MvPolynomial σ F →+* F ⊗[S] A :=
    actualFibreTensorPolynomial (S := S) (F := F) coords
  let ψ : MvPolynomial σ D →+* MvPolynomial σ F := MvPolynomial.map ((algebraMap S F).comp disk)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero φ⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x + y, (map_add φ x y).trans (congrArg₂ (· + ·) hx hy)⟩
  | tmul f a =>
    obtain ⟨x,hx⟩ := generated a
    have compare : φ (ψ x) = r (MvPolynomial.eval₂Hom ((algebraMap S A).comp disk) coords x) :=
      DFunLike.congr_fun (actualFibreTensorPolynomial_compare (F := F) disk coords) x
    have read : φ (MvPolynomial.C f) = l f := MvPolynomial.eval₂Hom_C _ _ _
    refine ⟨MvPolynomial.C f * ψ x, ?_⟩
    change φ (MvPolynomial.C f * ψ x) = f ⊗ₜ[S] a
    rw [map_mul, read, compare, hx]
    change (f ⊗ₜ[S] (1 : A)) * ((1 : F) ⊗ₜ[S] a) = f ⊗ₜ[S] a
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

#print axioms actualFibreTensorPolynomial_surjective
end HigherReconstruction.D5ActualAffine
end
