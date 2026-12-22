import D5GeoActualCartanFibrePolynomial

/-! The actual Cartan equation depends only on the Weyl orbit, not
merely its critical-point indicator. Here descent is on the points
of the already defined orbit quotient, not a new analytic chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {K : Type u} [Field K]

theorem actualCartanFamilyF_weyl {w : GL K} (hw : WeylMap w) (b : Vec K) :
    familyF (w b) = familyF b := by
  obtain ⟨p, ε, hε, _, he⟩ := hw
  have h (i : Index) : (w b) (p i) = (1 : K) * ε i * b i := by
    simpa only [one_mul] using on_coordinates he b i
  have hs := scale_F (s := (1 : K)) hε h
  simpa only [one_pow, map_one, one_mul, Polynomial.comp_X] using hs

theorem actualCartanFibrePolynomial_weyl {w : GL K} (hw : WeylMap w) (b : Vec K) :
    ActualCartanFibrePolynomial (w b) = ActualCartanFibrePolynomial b := by
  have hG : familyG (w b) = familyG b :=
    congrArg Polynomial.divX (actualCartanFamilyF_weyl hw b)
  simp only [ActualCartanFibrePolynomial, hG, hw.product b]

namespace QuotientMap
variable {B : Type v} (Q : QuotientMap K B)

theorem actualCartanFibrePolynomial_same_fibre {b d : Vec K} (h : Q.proj b = Q.proj d) :
    ActualCartanFibrePolynomial b = ActualCartanFibrePolynomial d := by
  obtain ⟨w, hw, e⟩ := (Q.fibres b d).mp h
  rw [← e, actualCartanFibrePolynomial_weyl hw]

def actualCartanFibrePolynomialAt (p : B) : MvPolynomial (Fin 3) K :=
  ActualCartanFibrePolynomial (Classical.choose (Q.onto p))

theorem actualCartanFibrePolynomialAt_reads (p : B) (b : Vec K) (h : Q.proj b = p) :
    Q.actualCartanFibrePolynomialAt p = ActualCartanFibrePolynomial b :=
  Q.actualCartanFibrePolynomial_same_fibre ((Classical.choose_spec (Q.onto p)).trans h.symm)

#print axioms actualCartanFibrePolynomial_same_fibre
#print axioms actualCartanFibrePolynomialAt_reads
end QuotientMap
#print axioms actualCartanFamilyF_weyl
#print axioms actualCartanFibrePolynomial_weyl
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
