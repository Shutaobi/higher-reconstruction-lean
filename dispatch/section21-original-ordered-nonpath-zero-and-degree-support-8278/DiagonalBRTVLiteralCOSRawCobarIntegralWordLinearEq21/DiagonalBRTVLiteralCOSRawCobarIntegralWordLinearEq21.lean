import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarIntegralWordSupport21

/-! Same-degree finite support suffices for extending an equality of
linear maps tested only on the original words of that degree. The
support is computed by the literal raw word equivalence, not by
any quotient or by an assumed grading on a substitute carrier. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
open scoped BigOperators
variable (K : Type) [Field K] (J : ℤ → Type)

theorem rawCobBlockWordLinear_eqOnIntegralPiece21 {M : Type} [AddCommGroup M] [Module K M]
    (n : ℤ) (f g : RawBlockAlgebra21 K J →ₗ[K] M)
    (h : ∀ bs : List (NonemptyBlock21 J), rawCobBlockWeight21 bs = n →
      f (rawCobBlockWord21 K bs) = g (rawCobBlockWord21 K bs))
    (x : RawBlockAlgebra21 K J) (hx : x ∈ rawCobIntegralPiece21 K J n) :
    f x = g x := by
  classical
  let e := rawCobWordCoordinates21 K J
  let v := e x
  have hv (w : FreeMonoid (NonemptyBlock21 J)) (hw : w ∈ v.support) :
      rawCobBlockWeight21 (FreeMonoid.toList w) = n :=
    (mem_rawCobIntegralPiece21 (k:=K) n x).1 hx w hw
  have he (w : FreeMonoid (NonemptyBlock21 J)) :
      e.symm (Finsupp.single w (1 : K)) = rawCobBlockWord21 K (FreeMonoid.toList w) := by
    have hread : e (rawCobBlockWord21 K (FreeMonoid.toList w)) =
        Finsupp.single w 1 :=
      rawCobWordCoordinates_word21 (k:=K) (FreeMonoid.toList w)
    exact e.injective ((e.apply_symm_apply _).trans hread.symm)
  have hw (w : FreeMonoid (NonemptyBlock21 J)) (hi : w ∈ v.support) :
      f (e.symm (Finsupp.single w (v w))) = g (e.symm (Finsupp.single w (v w))) := by
    have hs : (Finsupp.single w (v w) : Words K (NonemptyBlock21 J)) =
        v w • Finsupp.single w (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs]
    simp only [map_smul, he w, h (FreeMonoid.toList w) (hv w hi)]
  have hsum : (∑ w ∈ v.support, e.symm (Finsupp.single w (v w))) = x := by
    calc
      _ = e.symm (∑ w ∈ v.support, Finsupp.single w (v w)) := (map_sum e.symm _ _).symm
      _ = e.symm v := congrArg e.symm (Finsupp.sum_single v)
      _ = x := e.symm_apply_apply x
  rw [← hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro w hi
  exact hw w hi

#print axioms rawCobBlockWordLinear_eqOnIntegralPiece21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
