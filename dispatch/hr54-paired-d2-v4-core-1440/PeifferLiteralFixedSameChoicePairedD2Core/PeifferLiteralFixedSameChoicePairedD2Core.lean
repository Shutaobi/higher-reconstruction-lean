import HigherReconstruction.PeifferLiteralFixedSameChoiceD2Eval
import HigherReconstruction.ITOrbit

/-! A typed view of the already checked paired evaluation, elaborated
on generic Parameter and Omega types rather than in concrete Corners. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter.LocalMap
universe u
set_option maxHeartbeats 140000

variable {k A B R S : Type u} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  [Ring S] [Algebra (O k) S] [Algebra k S] [IsScalarTower k (O k) S]
  {P : Parameter k A R} {Q : Parameter k B S} {φ : A ≃ₐ[k] B}
  (L : LocalMap P Q φ)

def NativeSameChoiceD2At (g₁ : P.actions.cycles) (g₂ : Q.actions.cycles)
    (ε : (Subring.center S)ˣ) (f : B → B → Omega k S) (a b c : B)
    (z₁ : Principal k R) (z₂ : Principal k S) : Prop :=
    let source : Omega k R := g₁.val (φ.symm a) (φ.symm b) (φ.symm c)
    let target : Omega k S := g₂.val a b c
    let boundary : Omega k S := FixedPhi.d2 Q.actions.left Q.actions.right f a b c
    Omega.unwrap (k:=k) (R:=S) boundary z₂ =
      Omega.unwrap (k:=k) (R:=R) (L.change.centre.symm (ε : Subring.center S) • source) z₁ -
        Omega.unwrap (k:=k) (R:=S) target z₂

end HigherReconstruction.ResidueDual.Parameter.LocalMap
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 180000
attribute [local instance] Series.isLocal Series.isNoetherian

variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  (P : Pack k W.words.fragment.H0) (Q : Pack k Z.words.fragment.H0)
  (p : Represents W P) (q : Represents Z Q)
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

theorem nativeSameChoicePairedD2_ofEquation
    (s : (balanced W).Choice) (t : (balanced Z).Choice)
    (z₁ : ℕ → W.words.fragment.H0 → Principal k P.R)
    (z₂ : ℕ → W.words.fragment.H0 → Principal k Q.R)
    (hz : ∀ n x, (P.chart.intrinsic Q.chart φ).loc (z₁ n x) = z₂ n x)
    (h : ∃ (ε : (Subring.center Q.R)ˣ)
      (f : Z.words.fragment.H0 → Z.words.fragment.H0 → Omega k Q.R),
      (P.chart.intrinsic Q.chart φ).change.Equation
        ((p.coefficient s).cycle s) ((q.coefficient t).cycle t) ε f) :
    let L := P.chart.intrinsic Q.chart φ
    let g₁ := (p.coefficient s).cycle s
    let g₂ := (q.coefficient t).cycle t
    ∃ (ε : (Subring.center Q.R)ˣ)
      (f : Z.words.fragment.H0 → Z.words.fragment.H0 → Omega k Q.R),
      L.change.Equation g₁ g₂ ε f ∧
      ∀ (a b c : Z.words.fragment.H0) (n : ℕ) (x : W.words.fragment.H0),
        L.NativeSameChoiceD2At g₁ g₂ ε f a b c (z₁ n x) (z₂ n x) := by
  let L := P.chart.intrinsic Q.chart φ
  let g₁ := (p.coefficient s).cycle s
  let g₂ := (q.coefficient t).cycle t
  obtain ⟨ε,f,he⟩ := h
  refine ⟨ε,f,he,?_⟩
  intro a b c n x
  exact L.pairedD2_eval g₁ g₂ ε f he a b c (z₁ n x) (z₂ n x) (hz n x)

#print axioms nativeSameChoicePairedD2_ofEquation
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
