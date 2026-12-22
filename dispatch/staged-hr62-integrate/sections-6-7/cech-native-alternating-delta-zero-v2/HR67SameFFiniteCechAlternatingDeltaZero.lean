import HigherReconstruction.HR67SameFFiniteCechOrderedDifferential

/-! First Čech differential on any injective pair of actual cover indices.
In each summand we restrict the zero-cochain on exactly the enumerated
face obtained by Fin.succAbove. No result on the full Čech comparison or
higher direct image is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

private theorem nativeSameFFinTwo_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h : i.val < 2 := i.isLt
  have hv : i.val = 0 ∨ i.val = 1 := by omega
  exact hv.elim (fun v => Or.inl (Fin.ext v)) (fun v => Or.inr (Fin.ext v))

private theorem nativeSameFFinTwo_perm (p : Equiv.Perm (Fin 2)) :
    p = Equiv.refl (Fin 2) ∨ p = Equiv.swap (0 : Fin 2) 1 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rcases nativeSameFFinTwo_cases (p 0) with h₀ | h₀
  · have h₁ : p 1 = 1 := (nativeSameFFinTwo_cases (p 1)).resolve_left fun h =>
      hne (p.injective (h₀.trans h.symm))
    left
    apply Equiv.ext
    intro j
    rcases nativeSameFFinTwo_cases j with rfl | rfl
    · exact h₀
    · exact h₁
  · have h₁ : p 1 = 0 := (nativeSameFFinTwo_cases (p 1)).resolve_right fun h =>
      hne (p.injective (h₀.trans h.symm))
    right
    apply Equiv.ext
    intro j
    rcases nativeSameFFinTwo_cases j with rfl | rfl
    · exact h₀.trans (Equiv.swap_apply_left _ _).symm
    · exact h₁.trans (Equiv.swap_apply_right _ _).symm

private theorem nativeSameFFinTwo_positionSign (p : Equiv.Perm (Fin 2)) (j : Fin 2) :
    (-1 : ℤ) ^ (j : ℕ) = (Equiv.Perm.sign p : ℤ) * (-1 : ℤ) ^ (p j : ℕ) := by
  rcases nativeSameFFinTwo_perm p with h | h
  · simpa only [h, Equiv.Perm.sign_refl, Equiv.refl_apply] using
      (one_mul ((-1 : ℤ) ^ (j : ℕ))).symm
  · have hne : (0 : Fin 2) ≠ 1 := by decide
    rcases nativeSameFFinTwo_cases j with rfl | rfl
    · have h₀ : (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) =
          ((-1 : ℤˣ) : ℤ) * (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) := by decide
      simpa only [h, Equiv.Perm.sign_swap hne, Equiv.swap_apply_left] using h₀
    · have h₁ : (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) =
          ((-1 : ℤˣ) : ℤ) * (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) := by decide
      simpa only [h, Equiv.Perm.sign_swap hne, Equiv.swap_apply_right] using h₁

private theorem nativeSameFFinTwo_signedSum {A : Type u} [AddCommGroup A]
    (p : Equiv.Perm (Fin 2)) (z : Fin 2 → A) :
    (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • z (p j)) =
      (Equiv.Perm.sign p : ℤ) • (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • z j) := by
  calc
    (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • z (p j)) =
        ∑ j : Fin 2, ((Equiv.Perm.sign p : ℤ) * (-1 : ℤ) ^ (p j : ℕ)) • z (p j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun i : ℤ => i • z (p j)) (nativeSameFFinTwo_positionSign p j)
    _ = (Equiv.Perm.sign p : ℤ) • (∑ j : Fin 2, (-1 : ℤ) ^ (p j : ℕ) • z (p j)) := by
      simp only [mul_smul, Finset.smul_sum]
    _ = _ := congrArg (fun y : A => (Equiv.Perm.sign p : ℤ) • y)
      (Fintype.sum_equiv p _ _ (fun _ => rfl))

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechAlternatingAt_zeroDegree
    (x : Slots (NativeSameFFiniteCechOSections X) 0)
    (s : Intersection (nativeSameFFiniteAffineSize X) 0) (t : Fin 1 ≃ ↥s.val) :
    nativeSameFFiniteCechAlternatingAt x s t = x s := by
  let e := (s.val.orderIsoOfFin s.property).toEquiv
  have h : t = e := by
    apply Equiv.ext
    intro i
    apply e.symm.injective
    apply Fin.ext
    have h₁ := (e.symm (t i)).isLt
    have h₂ := (e.symm (e i)).isLt
    change (e.symm (t i)).val = (e.symm (e i)).val
    omega
  rw [h]
  exact nativeSameFFiniteCechAlternatingAt_ordered x s

theorem nativeSameFFiniteCechAlternatingDeltaZero
    (f : X ⟶ Spec R) (x : Slots (NativeSameFFiniteCechOSections X) 0)
    (s : Intersection (nativeSameFFiniteAffineSize X) 1) (t : Fin 2 ≃ ↥s.val) :
    nativeSameFFiniteCechAlternatingAt (nativeSameFFiniteCechOriginalODelta f 0 x) s t =
      ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
        nativeSameFFiniteCechOriginalOFaceRestriction f s (t j)
          (nativeSameFFiniteCechAlternatingAt x (face s (t j))
            (nativeSameFFiniteCechEnumeratedFace s t j)) := by
  simp only [nativeSameFFiniteCechAlternatingAt_zeroDegree]
  let e : Fin 2 ≃ ↥s.val := (s.val.orderIsoOfFin s.property).toEquiv
  let p : Equiv.Perm (Fin 2) := t.trans e.symm
  let z : Fin 2 → NativeSameFFiniteCechOSections X s.val := fun j =>
    nativeSameFFiniteCechOriginalOFaceRestriction f s (e j) (x (face s (e j)))
  have ht : p.trans e = t := by
    apply Equiv.ext
    intro j
    exact e.apply_symm_apply (t j)
  have hp :
      nativeSameFFiniteCechAlternatingAt (nativeSameFFiniteCechOriginalODelta f 0 x) s t =
        (Equiv.Perm.sign p : ℤ) • nativeSameFFiniteCechOriginalODelta f 0 x s := by
    rw [← ht, nativeSameFFiniteCechAlternatingAt_permute, nativeSameFFiniteCechAlternatingAt_ordered]
  have hd : nativeSameFFiniteCechOriginalODelta f 0 x s =
      ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • z j :=
    nativeSameFFiniteCechOriginalODelta_ordered f 0 x s
  rw [hp, hd, ← ht]
  exact (nativeSameFFinTwo_signedSum p z).symm

#print axioms nativeSameFFinTwo_signedSum
#print axioms nativeSameFFiniteCechAlternatingAt_zeroDegree
#print axioms nativeSameFFiniteCechAlternatingDeltaZero
end HigherReconstruction.D5ActualAffine
end
