import HROriginalKMClosedVSpecialization
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A prescribed original p/q coordinate cut at a literal scalar
has the ordinary polynomial ring in the other coordinate. This
will be used for the four exceptional components and two equations
through the middle chart, not as the coordinate ring of the whole fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] (j : Bool) (a : K)

def closedVAxisMark : ClosedVPivotPoly K := MvPolynomial.X j - MvPolynomial.C a

def closedVAxisIdeal : Ideal (ClosedVPivotPoly K) := Ideal.span {closedVAxisMark K j a}

def closedVAxisRead : ClosedVPivotPoly K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun k => if k = j then Polynomial.C a else Polynomial.X)

theorem closedVAxisRead_C (k : K) :
    closedVAxisRead K j a (MvPolynomial.C k) = Polynomial.C k :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem closedVAxisRead_selected :
    closedVAxisRead K j a (MvPolynomial.X j) = Polynomial.C a := by
  rw [closedVAxisRead, MvPolynomial.eval₂Hom_X', if_pos rfl]

theorem closedVAxisRead_other :
    closedVAxisRead K j a (MvPolynomial.X (!j)) = Polynomial.X := by
  rw [closedVAxisRead, MvPolynomial.eval₂Hom_X', if_neg (by cases j <;> decide)]

def closedVAxisRestore : Polynomial K →+* ClosedVPivotPoly K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (!j))

private theorem closedVAxisRestore_C (k : K) :
    closedVAxisRestore K j (Polynomial.C k) = MvPolynomial.C k := by
  simp only [closedVAxisRestore, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem closedVAxisRestore_X :
    closedVAxisRestore K j Polynomial.X = MvPolynomial.X (!j) := by
  simp only [closedVAxisRestore, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem closedVAxisRead_surjective : Function.Surjective (closedVAxisRead K j a) := by
  have h : (closedVAxisRead K j a).comp (closedVAxisRestore K j) = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext
    · intro k
      change closedVAxisRead K j a (closedVAxisRestore K j (Polynomial.C k)) = _
      rw [closedVAxisRestore_C, closedVAxisRead_C]
      rfl
    · change closedVAxisRead K j a (closedVAxisRestore K j Polynomial.X) = _
      rw [closedVAxisRestore_X, closedVAxisRead_other]
      rfl
  exact fun p => ⟨closedVAxisRestore K j p, DFunLike.congr_fun h p⟩

private theorem closedVAxisMk_selected :
    Ideal.Quotient.mk (closedVAxisIdeal K j a) (MvPolynomial.X j) =
      Ideal.Quotient.mk (closedVAxisIdeal K j a) (MvPolynomial.C a) := by
  apply sub_eq_zero.mp
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem closedVAxisRead_ker : RingHom.ker (closedVAxisRead K j a) = closedVAxisIdeal K j a := by
  let m := Ideal.Quotient.mk (closedVAxisIdeal K j a)
  have he : m = (m.comp (closedVAxisRestore K j)).comp (closedVAxisRead K j a) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change m (MvPolynomial.C k) = m (closedVAxisRestore K j (closedVAxisRead K j a (MvPolynomial.C k)))
      rw [closedVAxisRead_C, closedVAxisRestore_C]
    · intro l
      by_cases h : l = j
      · subst l
        change m (MvPolynomial.X j) = m (closedVAxisRestore K j (closedVAxisRead K j a (MvPolynomial.X j)))
        rw [closedVAxisRead_selected, closedVAxisRestore_C]
        exact closedVAxisMk_selected K j a
      · have h' : l = !j := by cases j <;> cases l <;> simp_all
        subst l
        change m (MvPolynomial.X (!j)) = m (closedVAxisRestore K j (closedVAxisRead K j a (MvPolynomial.X (!j))))
        rw [closedVAxisRead_other, closedVAxisRestore_X]
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m x = 0
    have h := DFunLike.congr_fun he x
    change m x = m (closedVAxisRestore K j (closedVAxisRead K j a x)) at h
    rw [h, RingHom.mem_ker.mp hx, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    apply RingHom.mem_ker.mpr
    rw [closedVAxisMark, map_sub, closedVAxisRead_selected, closedVAxisRead_C, sub_self]

theorem closedVAxisIdeal_prime : (closedVAxisIdeal K j a).IsPrime := by
  rw [← closedVAxisRead_ker]
  exact RingHom.ker_isPrime _

def closedVAxisPolynomialEquiv : ClosedVPivotPoly K ⧸ closedVAxisIdeal K j a ≃+* Polynomial K :=
  (Ideal.quotEquivOfEq (closedVAxisRead_ker K j a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (closedVAxisRead_surjective K j a))

theorem closedVAxisPolynomialEquiv_read (x : ClosedVPivotPoly K) :
    closedVAxisPolynomialEquiv K j a (Ideal.Quotient.mk _ x) = closedVAxisRead K j a x :=
  RingHom.quotientKerEquivOfSurjective_apply_mk (closedVAxisRead_surjective K j a) x

#print axioms closedVAxisRead_ker
#print axioms closedVAxisIdeal_prime
#print axioms closedVAxisPolynomialEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
