import HigherReconstruction.PaperJoins.Sec043OriginalGood0Ingress

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] (P : Negative k)

/-- If the unit dies in raw H⁰ of the original dg algebra, multiplication on the
left by a degree −1 primitive of that very unit contracts its underlying complex. -/
theorem originalZeroContraction (h0 : Subsingleton (H P.D 0)) :
    ∃ h ∈ P.D.W (-1), P.D.d h = 1 ∧
      ∀ x : P.D.T, P.D.d (h * x) + h * P.D.d x = x := by
  let e : At.cycles P.D.W P.D.d 0 := ⟨1, P.D.valid.unit, P.D.d_one⟩
  have he : (At.boundaries P.D.W P.D.d 0).mkQ e = 0 := h0.elim _ _
  obtain ⟨h, hw, dh⟩ := (At.zero_iff e).mp he
  have hw' : h ∈ P.D.W (-1) := hw
  have dh' : P.D.d h = 1 := dh
  have sign : koszulSign k (-1 : ℤ) = -1 := by
    rw [koszulSign, if_neg (by decide)]
  refine ⟨h, hw', dh', ?_⟩
  intro x
  calc
    P.D.d (h * x) + h * P.D.d x = (x - h * P.D.d x) + h * P.D.d x := by
      rw [P.D.valid.leibniz hw', dh', one_mul, sign, neg_smul, one_smul, sub_eq_add_neg]
    _ = x := sub_add_cancel _ _

theorem originalZeroAllDegrees (h0 : Subsingleton (H P.D 0)) (j : ℤ) :
    Subsingleton (H P.D j) := by
  obtain ⟨h, hw, _, hc⟩ := originalZeroContraction P h0
  have van (x : H P.D j) : x = 0 := by
    obtain ⟨z, rfl⟩ := (At.boundaries P.D.W P.D.d j).mkQ_surjective x
    apply (At.zero_iff z).mpr
    refine ⟨h * z.val, ?_, ?_⟩
    · have hj : (-1 : ℤ) + j = j - 1 := by omega
      rw [← hj]
      exact P.D.valid.product hw z.property.1
    · have dz : P.D.d z.val = 0 := z.property.2
      simpa only [dz, mul_zero, add_zero] using hc z.val
  exact ⟨fun x y => (van x).trans (van y).symm⟩

theorem originalGoodZeroCarrier (h0 : Subsingleton (H P.D 0)) :
    Subsingleton (P.Trunc 0) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := (baseLabel_bijective P).surjective x
  obtain ⟨b, rfl⟩ := (baseLabel_bijective P).surjective y
  exact congrArg (baseLabel P) (h0.elim a b)

/-- The strict quasi-isomorphism points FROM the original algebra to its own
good-zero quotient. In this case the target ring is zero by originalGoodZeroCarrier. -/
def originalGoodZeroEdge (h0 : Subsingleton (H P.D 0)) : Edge P.D (P.good 0) where
  f := P.projection 0
  qi := by
    intro j
    rcases le_or_gt (0 : ℤ) j with hj | hj
    · exact P.cohomology_bijective 0 j hj
    · have src := originalZeroAllDegrees P h0 j
      have dst := P.cohomology_below 0 j hj
      exact ⟨fun _ _ _ => src.elim _ _, fun y => ⟨0, dst.elim _ y⟩⟩

#print axioms originalZeroContraction
#print axioms originalZeroAllDegrees
#print axioms originalGoodZeroCarrier
#print axioms originalGoodZeroEdge
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
