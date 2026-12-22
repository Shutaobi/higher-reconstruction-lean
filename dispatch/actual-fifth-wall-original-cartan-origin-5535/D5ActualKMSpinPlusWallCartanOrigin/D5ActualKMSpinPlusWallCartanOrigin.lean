import D5ActualKMSpinPlusWallUSixthBase

/-! Under the *actual* wall-to-Cartan-origin coefficient map, the
original positive spin-line chart loses no point: its P_u H
denominator becomes one without imposing that its chart variable is zero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u v
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallUSixthDenom_read_one_of_roots
    {R : Type v} [CommRing R] (g : Polynomial (ActualKMSpinPlusWallBase K) →+* R)
    (h : ∀ j : Fin 5, g (C (actualKMSpinPlusWallRead K (MvPolynomial.X j))) = 0) :
    g (actualKMSpinPlusWallUSixthDenom K) = 1 := by
  let f := g.comp (actualKMSpinPlusWallUSixthBaseRead K)
  have hroot (j : Fin 5) : f (oldURoot K j) = 0 :=
    (congrArg (fun x => g x) (actualKMSpinPlusWallUSixthBaseRead_root K j)).trans (h j)
  have hz : f (oldUZ K) = 0 := by
    let a := actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5))
    have ha : g (C a) = 0 := h (3 : Fin 5)
    calc
      _ = g (-C (a^2)) := congrArg (fun x => g x) (actualKMSpinPlusWallUSixthBaseRead_Z K)
      _ = -(g (C a))^2 := by rw [map_neg, map_pow (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)), map_pow g]
      _ = _ := by rw [ha, zero_pow (by decide : 2 ≠ 0), neg_zero]
  have hLambda (j : Fin 5) : f (oldULambda K j) = 1 := by
    rw [oldULambda, map_add, map_one, map_mul, hroot, mul_zero, add_zero]
  have hH : f (oldUH K) = 1 := by
    rw [oldUH, map_add, map_one, map_mul, hz, mul_zero, add_zero]
  change f (oldUPu K * oldUH K) = 1
  rw [map_mul, hH, mul_one, oldUPu, map_prod]
  simp only [hLambda, Finset.prod_const_one]

def actualKMSpinPlusWallCartanOrigin : ActualKMSpinPlusWallBase K →+* K := by
  let m : OriginalParameters K →+* K := MvPolynomial.eval (fun _ : Fin 5 => 0)
  have hz : m (actualKMSpinPlusWallEquation K) = 0 := by
    simp only [m, actualKMSpinPlusWallEquation, map_add, MvPolynomial.eval_X, add_zero]
  have h : actualKMSpinPlusWallIdeal K ≤ RingHom.ker m := by
    apply Ideal.span_le.mpr
    intro z hz'
    exact RingHom.mem_ker.mpr ((congrArg m (Set.mem_singleton_iff.mp hz')).trans hz)
  exact Ideal.Quotient.lift (actualKMSpinPlusWallIdeal K) m (fun x hx => RingHom.mem_ker.mp (h hx))

theorem actualKMSpinPlusWallCartanOrigin_root (j : Fin 5) :
    actualKMSpinPlusWallCartanOrigin K (actualKMSpinPlusWallRead K (MvPolynomial.X j)) = 0 := by
  change MvPolynomial.eval (fun _ : Fin 5 => (0 : K)) (MvPolynomial.X j) = 0
  exact MvPolynomial.eval_X _ _

theorem actualKMSpinPlusWallOriginDeno_literal :
    (Polynomial.mapRingHom (actualKMSpinPlusWallCartanOrigin K)) (actualKMSpinPlusWallUSixthDenom K) = 1 := by
  apply actualKMSpinPlusWallUSixthDenom_read_one_of_roots K
  intro j
  change Polynomial.map (actualKMSpinPlusWallCartanOrigin K)
    (C (actualKMSpinPlusWallRead K (MvPolynomial.X j))) = 0
  rw [Polynomial.map_C, actualKMSpinPlusWallCartanOrigin_root, map_zero]

#print axioms actualKMSpinPlusWallUSixthDenom_read_one_of_roots
#print axioms actualKMSpinPlusWallCartanOrigin_root
#print axioms actualKMSpinPlusWallOriginDeno_literal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
