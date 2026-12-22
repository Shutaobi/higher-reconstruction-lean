import HROriginalKMClosedVSpecialization

/-! The first specialization kills exactly the five Weyl roots.
The proof is by the typed quotient universal property on the original
old EAt, without changing either of its two p/q coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

private theorem closedVPivotRestore_ground (r : Fin 5) (a : K) :
    closedVPivotRestore K r (MvPolynomial.C a) = eAtCoeff K r (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem closedVPivotRestore_variable (r : Fin 5) (j : Bool) :
    closedVPivotRestore K r (MvPolynomial.X j) = eAtMk K r (MvPolynomial.X j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

def closedVPivotRootIdeal (r : Fin 5) : Ideal (EAt K r) :=
  Ideal.span (Set.range (closedVb K r))

private theorem closedVPivotRootMk_b (r j : Fin 5) :
    Ideal.Quotient.mk (closedVPivotRootIdeal K r) (closedVb K r j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))

theorem closedVPivotRoot_mk_reads (r : Fin 5) (x : EAt K r) :
    Ideal.Quotient.mk (closedVPivotRootIdeal K r) x =
      Ideal.Quotient.mk (closedVPivotRootIdeal K r)
        (closedVPivotRestore K r (closedVPivotSpecialize K r x)) := by
  let J := closedVPivotRootIdeal K r
  let R := EAt K r
  let Q := R ⧸ J
  let m : R →+* Q := Ideal.Quotient.mk J
  let k : R →+* R := (closedVPivotRestore K r).comp (closedVPivotSpecialize K r)
  let L := m.comp (eAtMk K r)
  let T := (m.comp k).comp (eAtMk K r)
  have hC : L.comp MvPolynomial.C = T.comp MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change m (eAtCoeff K r (MvPolynomial.C a)) =
        m (closedVPivotRestore K r (closedVPivotSpecialize K r (eAtCoeff K r (MvPolynomial.C a))))
      rw [closedVPivotSpecialize_ground, closedVPivotRestore_ground]
    · intro j
      cases j with
      | none =>
        change m (eAtCoeff K r (MvPolynomial.X none)) =
          m (closedVPivotRestore K r (closedVPivotSpecialize K r (eAtCoeff K r (MvPolynomial.X none))))
        rw [closedVPivotSpecialize_v, map_mul, closedVPivotRestore_variable,
          closedVPivotRestore_variable]
        change m (eAtCoeff K r (MvPolynomial.X none)) = m (pAt K r * qAt K r)
        rw [universal_residual_pq, ell, map_add, map_add]
        change _ = _ + m (closedVb K r r)
        rw [closedVPivotRootMk_b, add_zero]
      | some j =>
        change m (closedVb K r j) =
          m (closedVPivotRestore K r (closedVPivotSpecialize K r (closedVb K r j)))
        rw [closedVPivotSpecialize_b, map_zero, map_zero, closedVPivotRootMk_b]
  have h : L = T := by
    apply MvPolynomial.ringHom_ext
    · exact DFunLike.congr_fun hC
    · intro j
      change m (eAtMk K r (MvPolynomial.X j)) =
        m (closedVPivotRestore K r (closedVPivotSpecialize K r (eAtMk K r (MvPolynomial.X j))))
      rw [closedVPivotSpecialize_PQ, closedVPivotRestore_variable]
  have hm : m = m.comp k := Ideal.Quotient.ringHom_ext h
  exact DFunLike.congr_fun hm x

theorem closedVPivotSpecialize_ker (r : Fin 5) :
    RingHom.ker (closedVPivotSpecialize K r) = closedVPivotRootIdeal K r := by
  apply le_antisymm
  · intro x hx
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [closedVPivotRoot_mk_reads K r x, RingHom.mem_ker.mp hx, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.mpr (closedVPivotSpecialize_b K r j)

#print axioms closedVPivotRoot_mk_reads
#print axioms closedVPivotSpecialize_ker
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
