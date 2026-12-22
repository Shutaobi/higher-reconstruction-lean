import HigherReconstruction.FixedPhi

/-! Transport of the original normalized equation under the actual
BKS inverse-suspension sign, preserving the same central unit. -/
noncomputable section
namespace HigherReconstruction.FixedPhi.Change

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [Module C M] [Module D N] [SMulCommClass C k M] [SMulCommClass D k N]
  {a : Actions k C A M} {b : Actions k D B N} {φ : A ≃ₐ[k] B}

theorem literalEquation_neg_sameUnit31 (T : Change a b φ)
    (x : a.cycles) (y : b.cycles) (u : Dˣ) (f : B → B → N)
    (h : T.Equation x y u f) :
    T.Equation (-x) (-y) u (fun i j => -f i j) := by
  have hf : Normal2 k f := h.1
  constructor
  · constructor
    · intro i i' j
      rw [hf.add1]
      abel
    · intro i j j'
      rw [hf.add2]
      abel
    · intro r i j
      rw [hf.smul1, smul_neg]
    · intro r i j
      rw [hf.smul2, smul_neg]
    · intro i
      rw [hf.one1, neg_zero]
    · intro i
      rw [hf.one2, neg_zero]
  · funext i j l
    have h₀ : d2 b.left b.right f =
        (u : D) • T.coeff.push3 x.val - y.val := h.2
    have h₁ : d2 b.left b.right f i j l =
        (u : D) • T.coeff.e (x.val (φ.symm i) (φ.symm j) (φ.symm l)) - y.val i j l :=
      congrFun (congrFun (congrFun h₀ i) j) l
    calc
      _ = -(d2 b.left b.right f i j l) := by
        simp only [d2, Actions.left, Actions.right, map_neg, LinearMap.neg_apply]
        abel
      _ = _ := by
        change -(d2 b.left b.right f i j l) =
          (u : D) • T.coeff.e (-(x.val (φ.symm i) (φ.symm j) (φ.symm l))) - (-y.val i j l)
        rw [h₁, map_neg, smul_neg]
        abel

#print axioms literalEquation_neg_sameUnit31
end HigherReconstruction.FixedPhi.Change
end
