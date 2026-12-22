import HigherReconstruction.D5GeoGradedPair
/-! Pull the inverse of the *specified* period back through Booth on
nonpositive cohomology. The class in degree -2 is characterized
uniquely by this comparison, not by the unmarked ordinary algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic
universe u
variable {K : Type u} [Field K] {A A' L L' : AlgebraDG K}
  {R S : Type u} [Ring R] [Algebra K R] [Ring S] [Algebra K S]
  {p : Period L} {q : Period L'} {m : Mark L R} {n : Mark L' S}
  {φ : R ≃ₐ[K] S} {b : Booth A L} {c : Booth A' L'}

def pullPeriod (b : Booth A L) (p : Period L) : H A (-2) :=
  (LinearEquiv.ofBijective _ (b.comparison (-2) (by decide))).symm (cls L (-2) p.y)

theorem pullPeriod_eq (b : Booth A L) (p : Period L) :
    b.xi.onH (-2) (pullPeriod b p) = cls L (-2) p.y :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (b.comparison (-2) (by decide))) _

theorem pullPeriod_unique (x : H A (-2)) :
    b.xi.onH (-2) x = cls L (-2) p.y ↔ x = pullPeriod b p := by
  rw [← pullPeriod_eq b p]
  exact (b.comparison (-2) (by decide)).injective.eq_iff

theorem Pair.chosen (f : Pair b c p q m n φ) :
    f.base.g (-2) (pullPeriod b p) = pullPeriod c q := by
  apply (c.comparison (-2) (by decide)).injective
  rw [f.square _ (by decide),pullPeriod_eq,pullPeriod_eq,f.inverse]

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
