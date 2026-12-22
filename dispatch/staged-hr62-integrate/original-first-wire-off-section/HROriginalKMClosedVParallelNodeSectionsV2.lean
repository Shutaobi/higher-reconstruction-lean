import HROriginalKMClosedVNilAxisMultiply

/-! The reduced three-branch chart with one transverse axis and
parallel marks 0 and 1. Its section rings are polynomial triples
with *two distinct* node equalities, not a triple point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

def closedVPointValue (a : K) : Polynomial K →+* K :=
  Polynomial.eval₂RingHom (RingHom.id K) a

@[simp] theorem closedVPointValue_C (a b : K) : closedVPointValue K a (C b) = b := by
  simp only [closedVPointValue, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.id_apply]
@[simp] theorem closedVPointValue_X (a : K) : closedVPointValue K a X = a := by
  simp only [closedVPointValue, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem closedVParallelNode_value (j : Bool) (a : K) (P : ClosedVPivotPoly K) :
    closedVPointValue K a (closedVAxisRead K (!j) 0 P) =
      closedVPointValue K 0 (closedVAxisRead K j a P) := by
  have h : (closedVPointValue K a).comp (closedVAxisRead K (!j) 0) =
      (closedVPointValue K 0).comp (closedVAxisRead K j a) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change closedVPointValue K a (closedVAxisRead K (!j) 0 (MvPolynomial.C x)) =
        closedVPointValue K 0 (closedVAxisRead K j a (MvPolynomial.C x))
      rw [closedVAxisRead_C, closedVAxisRead_C, closedVPointValue_C, closedVPointValue_C]
    · intro k
      change closedVPointValue K a (closedVAxisRead K (!j) 0 (MvPolynomial.X k)) =
        closedVPointValue K 0 (closedVAxisRead K j a (MvPolynomial.X k))
      by_cases h : k=j
      · subst k
        have hh : closedVAxisRead K (!j) 0 (MvPolynomial.X j) = X := by
          have hf := closedVAxisRead_other K (!j) 0
          rwa [Bool.not_not] at hf
        rw [hh, closedVAxisRead_selected, closedVPointValue_X, closedVPointValue_C]
      · have hh : k = !j := by cases j <;> cases k <;> simp_all
        subst k
        rw [closedVAxisRead_selected, closedVAxisRead_other, closedVPointValue_C, closedVPointValue_X]
  exact DFunLike.congr_fun h P

private theorem closedVAxisRead_restore_at (j : Bool) (a : K) (P : Polynomial K) :
    closedVAxisRead K j a (closedVAxisRestore K j P) = P := by
  have h : (closedVAxisRead K j a).comp (closedVAxisRestore K j) = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext
    · intro b
      change closedVAxisRead K j a (closedVAxisRestore K j (C b)) = C b
      rw [closedVAxisRestore_C_read, closedVAxisRead_C]
    · change closedVAxisRead K j a (closedVAxisRestore K j X) = X
      rw [closedVAxisRestore_X_read, closedVAxisRead_other]
  exact DFunLike.congr_fun h P

private theorem closedVAxisRead_restore_at_cross (j : Bool) (a : K) (P : Polynomial K) :
    closedVAxisRead K j a (closedVAxisRestore K (!j) P) = C (closedVPointValue K a P) := by
  have h : (closedVAxisRead K j a).comp (closedVAxisRestore K (!j)) = C.comp (closedVPointValue K a) := by
    apply Polynomial.ringHom_ext
    · intro b
      change closedVAxisRead K j a (closedVAxisRestore K (!j) (C b)) = C (closedVPointValue K a (C b))
      rw [closedVAxisRestore_C_read, closedVAxisRead_C, closedVPointValue_C]
    · change closedVAxisRead K j a (closedVAxisRestore K (!j) X) = C (closedVPointValue K a X)
      rw [closedVAxisRestore_X_read, Bool.not_not, closedVAxisRead_selected, closedVPointValue_X]
  exact DFunLike.congr_fun h P

theorem closedVParallelNode_sections (j : Bool) (G A B : Polynomial K)
    (hA : closedVPointValue K 0 A = closedVPointValue K 0 G)
    (hB : closedVPointValue K 0 B = closedVPointValue K 1 G) :
    ∃ P : ClosedVPivotPoly K, closedVAxisRead K (!j) 0 P = G ∧
      closedVAxisRead K j 0 P = A ∧ closedVAxisRead K j 1 P = B := by
  let g0 := closedVPointValue K 0 G
  let g1 := closedVPointValue K 1 G
  let A0 := A - C g0
  let D := B - A - C (g1-g0)
  have h₀ : closedVPointValue K 0 A0 = 0 := by
    change closedVPointValue K 0 (A-C g0) = 0
    rw [map_sub, closedVPointValue_C, hA, sub_self]
  have h₁ : closedVPointValue K 0 D = 0 := by
    change closedVPointValue K 0 (B-A-C (g1-g0)) = 0
    rw [(closedVPointValue K 0).map_sub (B-A), (closedVPointValue K 0).map_sub B A,
      closedVPointValue_C, hA, hB, sub_self]
  refine ⟨closedVAxisRestore K (!j) G + closedVAxisRestore K j A0 + MvPolynomial.X j*closedVAxisRestore K j D, ?_⟩
  constructor
  · have hX : closedVAxisRead K (!j) 0 (MvPolynomial.X j) = X := by
      have h := closedVAxisRead_other K (!j) 0
      rwa [Bool.not_not] at h
    have hx (F : Polynomial K) : closedVAxisRead K (!j) 0 (closedVAxisRestore K j F) =
        C (closedVPointValue K 0 F) := by
      have h := closedVAxisRead_restore_at_cross K (!j) 0 F
      rwa [Bool.not_not] at h
    rw [map_add, map_add, map_mul, closedVAxisRead_restore_at, hx A0, hx D, hX, h₀, h₁,
      map_zero, add_zero, mul_zero, add_zero]
  · constructor
    · rw [map_add, map_add, map_mul, closedVAxisRead_restore_at_cross, closedVAxisRead_restore_at,
        closedVAxisRead_restore_at, closedVAxisRead_selected, map_zero, zero_mul, add_zero]
      change C g0 + (A-C g0) = A
      ring
    · rw [map_add, map_add, map_mul, closedVAxisRead_restore_at_cross, closedVAxisRead_restore_at,
        closedVAxisRead_restore_at, closedVAxisRead_selected, map_one, one_mul]
      change C g1 + (A-C g0) + (B-A-C (g1-g0)) = B
      rw [map_sub]
      ring

#print axioms closedVParallelNode_value
#print axioms closedVParallelNode_sections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
