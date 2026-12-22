import HigherReconstruction.MoserJetInverseZariski

/-! The actual action on jets with variable inputs and the literal
closed equations for a stabilizer in the paired point coordinates. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set MvPolynomial
open HigherReconstruction.Moser.AffineZariski
variable {k X I A : Type*} [Field k] [Fintype X] {n : ℕ}

theorem jetVariable_polynomial {c : A → I → k} (F : A → JetEndo k X n)
    (hF : ∀ x, Expressed (coefficientMap n) c (fun a => (F a).assign x))
    (P : A → JetVec k X n) (hP : Expressed (coefficientMap n) c P) :
    Expressed (coefficientMap n) c (fun a => (F a).run (P a)) := by
  intro j
  obtain ⟨b,hb⟩ := decode_coordinates (coefficient_injective (k:=k) (X:=X) n)
  have h (i : JetIndex X n) := jetWord_polynomial (c:=c) F hF (b i) j
  obtain ⟨p,hp⟩ := Expression.sum Finset.univ
    (fun i a => coefficientMap n (P a) i * coefficientMap n ((F a).run (b i)) j)
    (fun i _ => (hP i).mul (h i))
  refine ⟨p,fun a => (hp a).trans ?_⟩
  dsimp only
  change _ = coefficientMap n (endoLinear (F a) (P a)) j
  conv_rhs => rw [← hb (P a)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem fixedCyclic_polynomial (C : CyclicJet k X n) :
    ∃ P : Set (MvPolynomial (PairIndex X n) k),
      (cyclicStab C : Set (JetAut k X n)) =
        pairCoordinates n ⁻¹' zeroSet P := by
  classical
  obtain ⟨v,rfl⟩ := (cyclicProj_surj (k:=k) (X:=X) (n:=n)) C
  let b := Module.finBasis k (CyclicJet k X n)
  let target := b.equivFun.toLinearMap
  have h := linear_expression (E:=JetVec k X n) (F:=CyclicJet k X n) (P:=fun a : JetAut k X n => (a.run v : JetVec k X n))
    (coefficient_injective (k:=k) (X:=X) n)
    (jetWord_polynomial (c:=pairCoordinates (k:=k) n) (fun a : JetAut k X n => a.val)
      (fun x i => Expression.coord (Sum.inl (x,i))) v)
    (cyclicProj k X n) target
  choose q hq using h
  refine ⟨range (fun i => q i - MvPolynomial.C (target (cyclicProj k X n v) i)),?_⟩
  ext a
  change a • cyclicProj k X n v = cyclicProj k X n v ↔
    ∀ p ∈ range (fun i => q i - MvPolynomial.C (target (cyclicProj k X n v) i)),
      MvPolynomial.eval (pairCoordinates n a) p = 0
  rw [JetAut.cyclic_action_proj]
  constructor
  · rintro r p ⟨i,rfl⟩
    rw [map_sub, hq, eval_C]
    dsimp only
    rw [r, sub_self]
  · intro s
    apply b.equivFun.injective
    funext i
    have e := s _ ⟨i,rfl⟩
    rw [map_sub, hq, eval_C] at e
    exact sub_eq_zero.mp e

theorem paired_stabilizer_closed (C : CyclicJet k X n) :
    @IsClosed _ (pairedZariski n) (cyclicStab C : Set (JetAut k X n)) := by
  letI : TopologicalSpace (PairIndex X n → k) := affineTopology (PairIndex X n) k
  letI : TopologicalSpace (JetAut k X n) := pairedZariski n
  obtain ⟨P,he⟩ := fixedCyclic_polynomial C
  rw [he]
  have hc : IsClosed (zeroSet P) := closed_iff.mpr ⟨P,rfl⟩
  exact hc.preimage (continuous_induced_dom (f := pairCoordinates n))

#print axioms jetVariable_polynomial
#print axioms paired_stabilizer_closed

end HigherReconstruction.Moser.InverseLimit
