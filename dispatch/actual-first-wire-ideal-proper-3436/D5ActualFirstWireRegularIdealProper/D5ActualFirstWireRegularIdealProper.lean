import D5ActualFirstWireSecondIncidenceNonzero

/-! The literal two-element wire ideals are proper over the original
universal field. This is the proper-*ideal* part of regular sequences,
not a claim that the geometric morphism is proper. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

private theorem freeEval_kills_first (k : Bool) (b : OldUBase K) :
    boolLinearIncidenceEval k (oldUV K) b (boolLinearIncidenceRel k (oldUV K) b) = 0 := by
  rw [boolLinearIncidenceRel, map_sub, map_add, map_mul, boolLinearIncidenceEval_free,
    boolLinearIncidenceEval_dep, boolLinearIncidenceEval_C, boolLinearIncidenceEval_C,
    sub_self]

private theorem firstRegularPoint_first (k : Bool) (b : OldUBase K) (x : K) :
    firstRegularPoint K k b x (boolLinearIncidenceRel k (oldUV K) b) = 0 :=
  (congrArg (Polynomial.eval₂RingHom (firstRegularCoeff K) x) (freeEval_kills_first K k b)).trans
    (map_zero _)

private theorem pair_span_ne_top {R : Type u} [CommRing R]
    (f : R →+* K) (a b : R) (ha : f a = 0) (hb : f b = 0) :
    Ideal.span ({a,b} : Set R) ≠ ⊤ := by
  intro eq
  have hker : Ideal.span ({a,b} : Set R) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact RingHom.mem_ker.mpr ha
    · have e : z = b := Set.mem_singleton_iff.mp hz
      exact RingHom.mem_ker.mpr (e.symm ▸ hb)
  have h1 : (1 : R) ∈ Ideal.span ({a,b} : Set R) := by rw [eq]; trivial
  exact one_ne_zero ((map_one f).symm.trans (RingHom.mem_ker.mp (hker h1)))

theorem firstUActual_wire_ideal_ne_top : firstUProdWireIdeal K ≠ ⊤ := by
  let p := -(firstRegularCoeff K (oldUP K))
  let f := firstRegularPoint K false (firstUActualMonicOffset K) p
  have h1 : f (firstUProdWireB K) = 0 := by
    rw [firstUActualMonic_eq]
    exact firstRegularPoint_first K false (firstUActualMonicOffset K) p
  have h2 : f (firstUProdWireC K) = 0 := by
    change firstRegularPoint K false (firstUActualMonicOffset K) p (firstUProdWireC K) = 0
    rw [firstUActual_second_at_specialized_point]
    exact neg_add_cancel _
  exact pair_span_ne_top K f (firstUProdWireB K) (firstUProdWireC K) h1 h2

theorem firstVActual_wire_ideal_ne_top : firstVProdWireIdeal K ≠ ⊤ := by
  let p := -(firstRegularCoeff K (oldUS K)) - firstRegularCoeff K (2 * oldUSigma K 5)
  let f := firstRegularPoint K true (firstVActualMonicOffset K) p
  have h1 : f (firstVProdWireA K) = 0 := by
    rw [firstVActualMonic_eq]
    exact firstRegularPoint_first K true (firstVActualMonicOffset K) p
  have h2 : f (firstVProdWireD K) = 0 := by
    change firstRegularPoint K true (firstVActualMonicOffset K) p (firstVProdWireD K) = 0
    rw [firstVActual_second_at_specialized_point]
    dsimp [p]
    ring
  exact pair_span_ne_top K f (firstVProdWireA K) (firstVProdWireD K) h1 h2

#print axioms firstUActual_wire_ideal_ne_top
#print axioms firstVActual_wire_ideal_ne_top
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
