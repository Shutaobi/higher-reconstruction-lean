import HigherReconstruction.MoserJetPolynomial

/-! Morphisms given by polynomial coordinates pull back polynomial zero
loci. Consequently the actual left and right translations and actual
truncation are continuous in the actual jet Zariski topology. -/

noncomputable section
namespace HigherReconstruction.Moser.AffineZariski

open Set MvPolynomial
variable {k I J A : Type*} [Field k]

theorem polynomial_preimage (c : A → I → k) (f : A → J → k)
    (h : ∀ j, Expression c (fun a => f a j)) (P : Set (MvPolynomial J k)) :
    ∃ Q : Set (MvPolynomial I k), f ⁻¹' zeroSet P = c ⁻¹' zeroSet Q := by
  choose q hq using h
  let L := MvPolynomial.eval₂Hom MvPolynomial.C q
  have eval_L (a : A) (p : MvPolynomial J k) :
      MvPolynomial.eval (c a) (L p) = MvPolynomial.eval (f a) p := by
    rw [map_eval₂Hom]
    have hC : (MvPolynomial.eval (c a)).comp MvPolynomial.C = RingHom.id k := by
      ext x
      exact eval_C _
    rw [hC]
    simp only [hq]
    rfl
  refine ⟨L '' P,?_⟩
  ext a
  constructor
  · intro ha
    change ∀ r ∈ L '' P, MvPolynomial.eval (c a) r = 0
    intro r hr
    obtain ⟨p,hp,he⟩ := hr
    rw [← he]
    exact (eval_L a p).trans (ha p hp)
  · intro ha
    change ∀ p ∈ P, MvPolynomial.eval (f a) p = 0
    intro p hp
    exact (eval_L a p).symm.trans (ha (L p) ⟨p,hp,rfl⟩)

#print axioms polynomial_preimage

end HigherReconstruction.Moser.AffineZariski

namespace HigherReconstruction.Moser.InverseLimit

open Set
open HigherReconstruction.Moser.AffineZariski
variable {k X : Type*} [Field k] [Fintype X] {n m : ℕ}

omit [Fintype X] in
theorem jetRegular (f : JetAut k X m → JetAut k X n)
    (h : ∀ i, Expression (autCoordinates m) (fun g => autCoordinates n (f g) i)) :
    @Continuous _ _ (jetZariski m) (jetZariski n) f := by
  letI : TopologicalSpace (JetAut k X m) := jetZariski m
  letI : TopologicalSpace (JetAut k X n) := jetZariski n
  apply continuous_iff_isClosed.mpr
  intro S hc
  obtain ⟨P,rfl⟩ := (jetZariski_closed_iff n S).mp hc
  obtain ⟨Q,hQ⟩ := polynomial_preimage (autCoordinates m)
    (fun a => autCoordinates n (f a)) h P
  apply (jetZariski_closed_iff m _).mpr
  exact ⟨Q,hQ⟩

theorem zariskiLeft (f : JetAut k X n) :
    @Continuous _ _ (jetZariski n) (jetZariski n) (fun g => f*g) :=
  jetRegular _ (leftCoordinates f)

theorem zariskiRight (f : JetAut k X n) :
    @Continuous _ _ (jetZariski n) (jetZariski n) (fun g => g*f) :=
  jetRegular _ (rightCoordinates f)

theorem zariskiDrop (h : n ≤ m) :
    @Continuous _ _ (jetZariski m) (jetZariski n) (JetAut.drop h : JetAut k X m → JetAut k X n) :=
  jetRegular _ (dropCoordinates h)

#print axioms zariskiLeft
#print axioms zariskiRight
#print axioms zariskiDrop

end HigherReconstruction.Moser.InverseLimit
