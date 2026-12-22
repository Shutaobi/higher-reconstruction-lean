import D5GeoActualCartanFibreDiscriminantSplit
import D5GeoActualCartanFibreGeometricDiscriminant

/-! Nonregular closed points on the literal hypersurface. The two
standard geometric inputs are the same as before; the split D5
calculation supplies the only square root that could occur. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {K : Type u} [Field K] [CharZero K]

theorem actualCartanFibreNonregularClosedPoint_iff_mirror_split (b : Vec K)
    (hJac : ActualCartanRationalJacobianCriterion b)
    (hres : ∀ p : Ideal (ActualCartanFibreRing b), p.IsMaximal → ActualCartanClosedResidue b p) :
    ActualCartanFibreNonregularClosedPoint b ↔ Mirror b :=
  (actualCartanFibreNonregularClosedPoint_iff_jacobian b hJac hres).trans
    (actualCartanFibreJacobian_exists_iff_mirror_split b)

namespace QuotientMap
variable {B : Type v} (Q : QuotientMap K B)

theorem actualCartanFibreNonregularQuotient_iff_disc_split (p : B)
    (hJac : ∀ b : Vec K, ActualCartanRationalJacobianCriterion b)
    (hres : ∀ (b : Vec K) (q : Ideal (ActualCartanFibreRing b)),
      q.IsMaximal → ActualCartanClosedResidue b q) :
    (∃ b : Vec K, Q.proj b = p ∧ ActualCartanFibreNonregularClosedPoint b) ↔ Q.disc p := by
  constructor
  · rintro ⟨b, e, h⟩
    exact ⟨b, e, (actualCartanFibreNonregularClosedPoint_iff_mirror_split b (hJac b) (hres b)).mp h⟩
  · rintro ⟨b, e, h⟩
    exact ⟨b, e, (actualCartanFibreNonregularClosedPoint_iff_mirror_split b (hJac b) (hres b)).mpr h⟩

#print axioms actualCartanFibreNonregularQuotient_iff_disc_split
end QuotientMap
#print axioms actualCartanFibreNonregularClosedPoint_iff_mirror_split
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
