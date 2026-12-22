import D5ActualOriginalCechPointProductDifferential

/-! At a literal point x of an original tuple window, the term
deleting the prepended anchor is c itself, and each other term
has the opposite sign of the matching term of dH. This uses the
same actual point sheaf and all-tuple restrictions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K))

local notation "CRead" => nativeD5OriginalCechPointProductRead K I
local notation "CD" => nativeD5OriginalCechPointProductDifferential K I
local notation "CH" => nativeD5OriginalCechPointProductH K I

theorem nativeD5OriginalCechPointProductHomotopy_at (n : ℕ)
    (c : NativeD5OriginalCechPointProductSlots K I (n+1)) (t : Fin (n+2) → Fin 6)
    {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    CRead (CH (n+1) (CD (n+1) c)) t hx =
      CRead c t hx - CRead (CD n (CH n c)) t hx := by
  let a := nativeD5OriginalCechPointAnchor K x
  let v := Fin.cons a t
  let hv := nativeD5OriginalCechPointAnchor_prepend_mem K t x hx
  let w (j : Fin (n+2)) : I x := CRead c
    (Fin.cons a (t ∘ j.succAbove))
    (nativeD5OriginalCechPointAnchor_prepend_mem K (t ∘ j.succAbove) x
      (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx))
  let z (i : Fin (n+3)) : I x := CRead c
    (v ∘ i.succAbove) (leOfHom (nativeD5OriginalCechAllTupleDrop K v i) hv)
  have hz : z 0 = CRead c t hx :=
    nativeD5OriginalCechPointProductRead_rename K I c
      (nativeD5OriginalCechTuplePrepend_drop_zero a t) _ _
  have hs (j : Fin (n+2)) : z j.succ = w j :=
    nativeD5OriginalCechPointProductRead_rename K I c
      (nativeD5OriginalCechTuplePrepend_drop_succ a t j) _ _
  have hsign (j : Fin (n+2)) :
      ((-1 : ℤ) ^ (j.succ : ℕ)) • z j.succ = - (((-1 : ℤ) ^ (j : ℕ)) • w j) := by
    rw [hs j, Fin.val_succ, pow_succ', neg_one_mul, neg_zsmul]
  have hleft : CRead (CD n (CH n c)) t hx =
      ∑ j : Fin (n+2), ((-1 : ℤ) ^ (j : ℕ)) • w j := by
    rw [nativeD5OriginalCechPointProductDifferential_read]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun b : I x => ((-1 : ℤ) ^ (j : ℕ)) • b)
      (nativeD5OriginalCechPointProductH_read K I n c (t ∘ j.succAbove)
        (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx))
  calc
    _ = CRead (CD (n+1) c) v hv :=
      nativeD5OriginalCechPointProductH_read K I (n+1) (CD (n+1) c) t hx
    _ = ∑ i : Fin (n+3), ((-1 : ℤ) ^ (i : ℕ)) • z i :=
      nativeD5OriginalCechPointProductDifferential_read K I (n+1) c v hv
    _ = z 0 + ∑ j : Fin (n+2), ((-1 : ℤ) ^ (j.succ : ℕ)) • z j.succ := by
      simpa only [Fin.val_zero, pow_zero, one_zsmul] using
        Fin.sum_univ_succ (fun i : Fin (n+3) => ((-1 : ℤ) ^ (i : ℕ)) • z i)
    _ = _ := by rw [hleft, hz]; simp only [hsign, Finset.sum_neg_distrib, sub_eq_add_neg]

#print axioms nativeD5OriginalCechPointProductHomotopy_at
end HigherReconstruction.D5ActualAffine
end
