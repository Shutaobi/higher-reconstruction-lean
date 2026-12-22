import HROriginalKMClosedVRadical

/-! Exact two-component normalization where the shifted binomial
and the coordinate-axis product are comaximal. Both section reads
are in the genuine reduced chart polynomial ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
universe u

private theorem separated_components_kernel {R : Type u} [CommRing R] (a b t : R) (h : b + t*a = 1) :
    Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {a*b} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {a} from hx.1)
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {b} from hx.2)
    refine Ideal.mem_span_singleton.mpr ⟨s+t*r, ?_⟩
    calc
      x = (b+t*a)*x := by rw [h, one_mul]
      _ = b*x + (t*a)*x := by ring
      _ = _ := by rw [show b*x = b*(a*s) from congrArg (fun z => b*z) hs,
                       show (t*a)*x = (t*a)*(b*r) from congrArg (fun z => (t*a)*z) hr]; ring
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨Ideal.mem_span_singleton.mpr ⟨b,rfl⟩, Ideal.mem_span_singleton.mpr ⟨a,mul_comm _ _⟩⟩

theorem separatedComponents_quotient_product {R : Type u} [CommRing R] (a b t : R) (h : b + t*a = 1) :
    ∃ E : (R ⧸ Ideal.span {a*b}) ≃+* (R ⧸ Ideal.span {a}) × (R ⧸ Ideal.span {b}),
      ∀ x, E (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := by
  let f := Ideal.Quotient.mk (Ideal.span {a})
  let g := Ideal.Quotient.mk (Ideal.span {b})
  let P := f.prod g
  have hk : RingHom.ker P = Ideal.span {a*b} := by
    have h₁ : RingHom.ker P = (Ideal.span {a}) ⊓ (Ideal.span {b}) := by
      ext z
      rw [RingHom.mem_ker]
      change (f z,g z) = (0,0) ↔ _
      constructor
      · intro h
        exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst h),
          Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd h)⟩
      · intro h
        exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr h.1) (Ideal.Quotient.eq_zero_iff_mem.mpr h.2)
    exact h₁.trans (separated_components_kernel a b t h)
  have hs : Function.Surjective P := by
    intro y
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective y.1
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective y.2
    have ha : f a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))
    have hb : g b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b))
    have hbf : f b = 1 := by
      have e := congrArg f h
      simpa only [f.map_add, f.map_mul, f.map_one, ha, mul_zero, add_zero] using e
    have htg : g (t*a) = 1 := by
      have e := congrArg g h
      simpa only [g.map_add, g.map_one, hb, zero_add] using e
    refine ⟨b*u + (t*a)*v, ?_⟩
    apply Prod.ext
    · change f (b*u + (t*a)*v) = y.1
      rw [f.map_add, f.map_mul b, f.map_mul (t*a), hbf, one_mul, f.map_mul t, ha, mul_zero, zero_mul, add_zero]
      exact hu
    · change g (b*u + (t*a)*v) = y.2
      rw [g.map_add, g.map_mul b, g.map_mul (t*a), hb, zero_mul, htg, one_mul, zero_add]
      exact hv
  let E := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  exact ⟨E, fun x => rfl⟩

variable (K : Type u) [Field K]
def closedVReducedAxisPart (r : Fin 5) : ClosedVPivotPoly K :=
  if r=0 then closedVp K else if r=1 then closedVv K else closedVq K

def closedVReducedAxisMult (r : Fin 5) : ClosedVPivotPoly K :=
  if r=0 then closedVp K*closedVq K^3 else if r=1 then closedVq K else closedVp K^2

def closedVReducedSeparatedBranch (r : Fin 5) : ClosedVPivotPoly K :=
  1 - closedVReducedAxisMult K r * closedVReducedAxisPart K r

theorem closedVReducedSeparatedBranch_factor (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    closedVReducedEquation r (closedVp K) (closedVq K) =
      closedVReducedAxisPart K r * closedVReducedSeparatedBranch K r := by
  rcases hr with he | he | he <;> subst r
  · change closedVp K*(1-closedVp K^2*closedVq K^3) = closedVp K*(1-(closedVp K*closedVq K^3)*closedVp K)
    ring
  · change closedVp K*closedVq K*(1-closedVp K*closedVq K^2) = closedVv K*(1-closedVq K*closedVv K)
    unfold closedVv
    ring
  · rfl

theorem closedVReducedSeparatedBranch_sections (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    ∃ E : (ClosedVPivotPoly K ⧸ Ideal.span {closedVReducedEquation r (closedVp K) (closedVq K)}) ≃+*
        (ClosedVPivotPoly K ⧸ Ideal.span {closedVReducedAxisPart K r}) ×
        (ClosedVPivotPoly K ⧸ Ideal.span {closedVReducedSeparatedBranch K r}),
      ∀ x, E (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := by
  rw [closedVReducedSeparatedBranch_factor K r hr]
  exact separatedComponents_quotient_product _ _ _ (sub_add_cancel _ _)

#print axioms separatedComponents_quotient_product
#print axioms closedVReducedSeparatedBranch_factor
#print axioms closedVReducedSeparatedBranch_sections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
