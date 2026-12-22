import HigherReconstruction.PeifferLiteralFixedPhiEquationNeg31

/-! One central unit with both actual equations after changing the
signed representative, before any concrete chart is elaborated. -/
noncomputable section
namespace HigherReconstruction.FixedPhi.Change
variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [Module C M] [Module D N] [SMulCommClass C k M] [SMulCommClass D k N]
  {a : Actions k C A M} {b : Actions k D B N} {φ : A ≃ₐ[k] B}

theorem literalSameUnitBoth31 (T : Change a b φ)
    (x m : a.cycles) (y n : b.cycles) (hm : m = -x) (hn : n = -y)
    (h : ∃ (u : Dˣ) (f : B → B → N), T.Equation x y u f) :
    ∃ (u : Dˣ) (f : B → B → N), T.Equation x y u f ∧
      T.Equation m n u (fun i j => -f i j) := by
  obtain ⟨u,f,hf⟩ := h
  refine ⟨u,f,hf,?_⟩
  rw [hm,hn]
  exact T.literalEquation_neg_sameUnit31 x y u f hf

#print axioms literalSameUnitBoth31
end HigherReconstruction.FixedPhi.Change
end
