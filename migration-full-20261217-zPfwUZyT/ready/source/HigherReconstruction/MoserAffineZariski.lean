import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.NoetherianSpace

/-! Zariski topology on affine evaluation points, constructed from actual
polynomial zero sets. No scheme-spectrum point identification is needed
for the descending closed-set argument. -/

noncomputable section
namespace HigherReconstruction.Moser.AffineZariski

open Set TopologicalSpace
open MvPolynomial

variable {k I : Type*} [Field k]

def zeroSet (P : Set (MvPolynomial I k)) : Set (I → k) :=
  {a | ∀ p ∈ P, MvPolynomial.eval a p = 0}

def closedFamily (I k : Type*) [Field k] : Set (Set (I → k)) := range (zeroSet (I:=I) (k:=k))

theorem empty_in : ∅ ∈ closedFamily I k := by
  refine ⟨{1}, ?_⟩
  ext a
  constructor
  · intro h
    exact one_ne_zero ((MvPolynomial.eval a).map_one ▸ (h 1 (by simp)))
  · exact False.elim

theorem inters_in (A : Set (Set (I → k))) (hA : A ⊆ closedFamily I k) :
    ⋂₀ A ∈ closedFamily I k := by
  choose P hP using fun a : A => hA a.property
  refine ⟨⋃ a : A, P a, ?_⟩
  ext x
  constructor
  · intro hx
    apply mem_sInter.mpr
    intro a ha
    have hx' : x ∈ zeroSet (P ⟨a,ha⟩) := fun p hp => hx p (mem_iUnion_of_mem ⟨a,ha⟩ hp)
    rw [hP ⟨a,ha⟩] at hx'
    exact hx'
  · intro hx p hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    have hw := mem_sInter.mp hx a.val a.property
    rw [← hP a] at hw
    exact hw p ha

theorem union_in (A : Set (I → k)) (hA : A ∈ closedFamily I k)
    (B : Set (I → k)) (hB : B ∈ closedFamily I k) :
    A ∪ B ∈ closedFamily I k := by
  obtain ⟨P,rfl⟩ := hA
  obtain ⟨Q,rfl⟩ := hB
  refine ⟨{r | ∃ p ∈ P, ∃ q ∈ Q, r = p*q}, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra he
    have hP : ¬ ∀ p ∈ P, MvPolynomial.eval x p = 0 := fun a => he (Or.inl a)
    have hQ : ¬ ∀ q ∈ Q, MvPolynomial.eval x q = 0 := fun a => he (Or.inr a)
    push_neg at hP hQ
    obtain ⟨p,hp,ep⟩ := hP
    obtain ⟨q,hq,eq⟩ := hQ
    have e := hx (p*q) ⟨p,hp,q,hq,rfl⟩
    rw [map_mul] at e
    exact (mul_ne_zero ep eq) e
  · rintro (hx | hx) _ ⟨p,hp,q,hq,rfl⟩
    · rw [map_mul, hx p hp, zero_mul]
    · rw [map_mul, hx q hq, mul_zero]

def affineTopology (I k : Type*) [Field k] : TopologicalSpace (I → k) :=
  TopologicalSpace.ofClosed (closedFamily I k) empty_in inters_in union_in

local instance : TopologicalSpace (I → k) := affineTopology I k

theorem closed_iff {A : Set (I → k)} : IsClosed A ↔ A ∈ closedFamily I k := by
  rw [← isOpen_compl_iff]
  change Aᶜᶜ ∈ closedFamily I k ↔ A ∈ closedFamily I k
  rw [compl_compl]

def vanishIdeal (A : Set (I → k)) : Ideal (MvPolynomial I k) :=
  ⨅ x : A, RingHom.ker (MvPolynomial.eval x.val)

theorem mem_vanish {A : Set (I → k)} {p : MvPolynomial I k} :
    p ∈ vanishIdeal A ↔ ∀ x ∈ A, MvPolynomial.eval x p = 0 := by
  simp [vanishIdeal]

theorem closed_zero_vanish {A : Set (I → k)} (h : IsClosed A) :
    zeroSet (vanishIdeal A : Set (MvPolynomial I k)) = A := by
  obtain ⟨P,he⟩ := closed_iff.mp h
  apply Subset.antisymm
  · intro x hx
    rw [← he]
    intro p hp
    apply hx
    apply mem_vanish.mpr
    intro y hy
    rw [← he] at hy
    exact hy p hp
  · intro x hx p hp
    exact mem_vanish.mp hp x hx

theorem vanish_strict {A B : Closeds (I → k)} (h : A < B) :
    vanishIdeal (B : Set (I → k)) < vanishIdeal (A : Set (I → k)) := by
  have incl : (A : Set (I → k)) ⊆ (B : Set (I → k)) := le_of_lt h
  refine lt_of_le_of_ne (fun p hp => mem_vanish.mpr (fun x hx => mem_vanish.mp hp x (incl hx))) ?_
  intro eq
  apply ne_of_lt h
  apply SetLike.coe_injective
  rw [← closed_zero_vanish A.isClosed, ← closed_zero_vanish B.isClosed, eq]

theorem finite_affine_noetherian [Finite I] : NoetherianSpace (I → k) := by
  apply ((noetherianSpace_TFAE (I → k)).out 0 1).mpr
  letI : IsNoetherianRing k := (isNoetherianRing_iff_ideal_fg k).mpr (fun J => by
    rcases J.eq_bot_or_top with h | h
    · rw [h]; exact Submodule.fg_bot
    · rw [h, ← Ideal.span_singleton_one]; exact Submodule.fg_span_singleton _)
  exact StrictAnti.wellFoundedLT (f := fun A : Closeds (I → k) => vanishIdeal (A : Set (I → k)))
    (fun _ _ h => vanish_strict h)

#print axioms finite_affine_noetherian
#print axioms closed_zero_vanish

end HigherReconstruction.Moser.AffineZariski
