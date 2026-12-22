import HROriginalKMMarkedP1Native
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The literal origin of the original left reciprocal chart, with its
scheme-theoretic equation lineX = 0, and its map to the same marked
projective line. No effective Cartier divisor on the total space is
constructed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (k : Type u) [CommRing k]

def nativeSameFMarkedP1LeftOriginEval : LineAffineRing k →+* k :=
  MvPolynomial.constantCoeff

theorem nativeSameFMarkedP1LeftOriginEval_C (c : k) :
    nativeSameFMarkedP1LeftOriginEval k (MvPolynomial.C c) = c :=
  MvPolynomial.constantCoeff_C Unit c

theorem nativeSameFMarkedP1LeftOriginEval_X :
    nativeSameFMarkedP1LeftOriginEval k (lineX k) = 0 :=
  MvPolynomial.constantCoeff_X k ()

theorem nativeSameFMarkedP1LeftOriginEval_ker :
    RingHom.ker (nativeSameFMarkedP1LeftOriginEval k) =
      Ideal.span ({lineX k} : Set (LineAffineRing k)) := by
  let I : Ideal (LineAffineRing k) := Ideal.span {lineX k}
  let q := Ideal.Quotient.mk I
  let e := nativeSameFMarkedP1LeftOriginEval k
  have hX : q (lineX k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hq (p : LineAffineRing k) : q p = q (MvPolynomial.C (e p)) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change q (MvPolynomial.C c) = q (MvPolynomial.C (nativeSameFMarkedP1LeftOriginEval k (MvPolynomial.C c)))
      rw [nativeSameFMarkedP1LeftOriginEval_C]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X _ i _ =>
      cases i
      have hx₀ : q (MvPolynomial.X (() : Unit)) = 0 := hX
      have he₀ : e (MvPolynomial.X (() : Unit)) = 0 := nativeSameFMarkedP1LeftOriginEval_X k
      simp only [map_mul, hx₀, he₀, mul_zero, map_zero]
  change RingHom.ker e = I
  apply le_antisymm
  · intro p hp
    have hp₀ : e p = 0 := hp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change q p = 0
    calc
      _ = q (MvPolynomial.C (e p)) := hq p
      _ = q (MvPolynomial.C 0) := congrArg (fun r : k => q (MvPolynomial.C r)) hp₀
      _ = 0 := by simp only [map_zero]
  · change Ideal.span ({lineX k} : Set (LineAffineRing k)) ≤ RingHom.ker e
    apply Ideal.span_le.mpr
    intro p hp
    obtain rfl : p = lineX k := Set.mem_singleton_iff.mp hp
    exact nativeSameFMarkedP1LeftOriginEval_X k

def nativeSameFMarkedP1LeftOriginAffineMap : lineBase k ⟶ lineAffine k :=
  Spec.map (CommRingCat.ofHom (nativeSameFMarkedP1LeftOriginEval k))

def nativeSameFMarkedP1LeftOriginMap : lineBase k ⟶ markedP1 k :=
  nativeSameFMarkedP1LeftOriginAffineMap k ≫ lineInclude k false

theorem nativeSameFMarkedP1LeftOriginMap_toBase :
    nativeSameFMarkedP1LeftOriginMap k ≫ lineToBase k = 𝟙 (lineBase k) := by
  rw [nativeSameFMarkedP1LeftOriginMap, Category.assoc, lineInclude_toBase]
  change Spec.map (CommRingCat.ofHom (nativeSameFMarkedP1LeftOriginEval k)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* LineAffineRing k)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hh : (nativeSameFMarkedP1LeftOriginEval k).comp (MvPolynomial.C : k →+* LineAffineRing k) =
      RingHom.id k := by
    ext c
    exact nativeSameFMarkedP1LeftOriginEval_C k c
  rw [hh]
  exact Spec.map_id (CommRingCat.of k)

section Field
variable (K : Type u) [Field K]

theorem nativeSameFMarkedP1LeftOriginAffine_isClosed :
    IsClosed ({(nativeSameFMarkedP1LeftOriginAffineMap K).base (IsLocalRing.closedPoint K)} :
      Set (lineAffine K)) := by
  change IsClosed ({PrimeSpectrum.comap (nativeSameFMarkedP1LeftOriginEval K)
    (IsLocalRing.closedPoint K)} : Set (PrimeSpectrum (LineAffineRing K)))
  exact PrimeSpectrum.comap_singleton_isClosed_of_surjective K
    (nativeSameFMarkedP1LeftOriginEval K)
    (fun b => ⟨MvPolynomial.C b, nativeSameFMarkedP1LeftOriginEval_C K b⟩)
    _ (IsLocalRing.isClosed_singleton_closedPoint K)

theorem nativeSameFMarkedP1LeftOriginAffine_lineX_mem :
    lineX K ∈ ((nativeSameFMarkedP1LeftOriginAffineMap K).base
      (IsLocalRing.closedPoint K)).asIdeal := by
  change nativeSameFMarkedP1LeftOriginEval K (lineX K) ∈ (IsLocalRing.closedPoint K).asIdeal
  rw [nativeSameFMarkedP1LeftOriginEval_X]
  exact Ideal.zero_mem _

end Field

#print axioms nativeSameFMarkedP1LeftOriginEval_ker
#print axioms nativeSameFMarkedP1LeftOriginMap_toBase
#print axioms nativeSameFMarkedP1LeftOriginAffine_isClosed
#print axioms nativeSameFMarkedP1LeftOriginAffine_lineX_mem
end HigherReconstruction.D5ActualAffine
end
