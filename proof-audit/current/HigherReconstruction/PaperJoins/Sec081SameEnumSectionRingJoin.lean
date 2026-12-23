import HigherReconstruction.PaperJoins.Sec081BoundedNoncommOverlapJoin
import HigherReconstruction.D5GeoCechFiniteCover
import Mathlib.Algebra.Algebra.Pi

namespace HigherReconstruction.FiniteCechArc.OriginalCover
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteCechArc
open scoped TensorProduct
universe u v w

variable {m : ℕ} {R : Type u} [CommRing R]
  (E : Finset (Fin m) → Type v) [∀ s, Ring (E s)] [∀ s, Algebra R (E s)]

/-- E(s) is the ring of sections of the SAME endomorphism sheaf on intersection s;
E(∅) is its global section ring, not the End of the module of global sections. -/
abbrev Sect (n : ℕ) := (s : Intersection m n) → E s.val

variable (res : ∀ {s t : Finset (Fin m)}, s ⊆ t → E s →ₐ[R] E t)

private def oneSlot (i : Fin m) : Intersection m 0 := ⟨{i}, by simp⟩

private theorem pairNonempty (s : Intersection m 1) : s.val.Nonempty := by
  apply Finset.card_pos.mp
  have h := s.property
  omega

private def hiSlot (s : Intersection m 1) : {i // i ∈ s.val} :=
  ⟨s.val.max' (pairNonempty s), s.val.max'_mem _⟩

private def loSlot (s : Intersection m 1) : {i // i ∈ s.val} :=
  ⟨s.val.min' (pairNonempty s), s.val.min'_mem _⟩

private def face (choose : (s : Intersection m 1) → {i // i ∈ s.val}) :
    Sect E 0 →ₐ[R] Sect E 1 :=
  Pi.algHom R (fun s : Intersection m 1 => E s.val) fun s =>
    (res (s := {(choose s).val}) (t := s.val) (Finset.singleton_subset_iff.mpr (choose s).property)).comp
      (Pi.evalAlgHom R (fun p : Intersection m 0 => E p.val) (oneSlot (choose s).val))

/-- Omit the smaller index: the positive face reads the larger singleton. -/
def facePlus : Sect E 0 →ₐ[R] Sect E 1 := face E res hiSlot

/-- Omit the larger index: the negative face reads the smaller singleton. -/
def faceMinus : Sect E 0 →ₐ[R] Sect E 1 := face E res loSlot

def sections : E ∅ →ₐ[R] Sect E 0 :=
  Pi.algHom R (fun p : Intersection m 0 => E p.val) fun p => res (Finset.empty_subset p.val)

variable (functorial : ∀ {s t v : Finset (Fin m)} (h : s ⊆ t) (j : t ⊆ v) (a : E s),
  res j (res h a) = res (fun _ hx => j (h hx)) a)

include functorial in
private theorem sections_match (a : E ∅) :
    facePlus E res (sections E res a) = faceMinus E res (sections E res a) := by
  have atFace (choose : (s : Intersection m 1) → {i // i ∈ s.val}) (p : Intersection m 1) :
      (face E res choose (sections E res a)) p = res (Finset.empty_subset p.val) a :=
    functorial (Finset.empty_subset ({(choose p).val} : Finset (Fin m)))
      (Finset.singleton_subset_iff.mpr (choose p).property) a
  funext p
  exact (atFace hiSlot p).trans (atFace loSlot p).symm

/- Ordinary sheaf gluing on this cover, before any change of coefficients. -/
variable (glue : ∀ a : Sect E 0, facePlus E res a = faceMinus E res a →
  ∃! x : E ∅, sections E res x = a)

private noncomputable def originalGlue :
    E ∅ ≃ₐ[R] (AlgHom.equalizer (R := R) (facePlus E res) (faceMinus E res)) := by
  let j := (sections E res).codRestrict
    (AlgHom.equalizer (R := R) (facePlus E res) (faceMinus E res))
    (sections_match E res functorial)
  refine AlgEquiv.ofBijective j ⟨?_, ?_⟩
  · intro x y e
    have h : sections E res x = sections E res y := congrArg Subtype.val e
    exact (glue (sections E res y) (sections_match E res functorial y)).unique h rfl
  · intro a
    obtain ⟨x, hx, _⟩ := glue a.val a.property
    exact ⟨x, Subtype.ext hx⟩

variable (positiveD : ∀ n, Sect E (n+1) →ₗ[R] Sect E (n+2))

/-- Actual positive differential is kept. In degree zero both restriction maps
are built from the two elements of the very same two-element intersection. -/
def differential : ∀ n, Sect E n →ₗ[R] Sect E (n+1)
  | 0 => (facePlus E res).toLinearMap - (faceMinus E res).toLinearMap
  | n+1 => positiveD n

variable (flatTerm : ∀ n, n ≤ m-1 → Module.Flat R (Sect E n))
  (tail : ∀ n, n < m-1 → Function.Exact (differential E res positiveD n)
    (differential E res positiveD (n+1)))
  (B : Type w) [CommRing B] [Algebra R B]

private theorem last_read : differential E res positiveD (m-1) = 0 := by
  apply LinearMap.ext
  intro _
  funext p
  exfalso
  have hc : p.val.card ≤ m := by simpa using Finset.card_le_univ p.val
  have hp := p.property
  omega

/-- Canonical specialization from ORIGINAL global sections into the changed
ring of matching tuples. No B-flatness and no input algebra isomorphism. -/
noncomputable def globalSpec : B ⊗[R] E ∅ ≃ₐ[B]
    (AlgHom.equalizer (R := B) (overlapMap B (facePlus E res)) (overlapMap B (faceMinus E res))) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
    (originalGlue E res functorial glue)).trans
    (boundedOverlap (Sect E) (differential E res positiveD) (m-1) flatTerm
      (last_read E res positiveD) tail B (facePlus E res) (faceMinus E res) rfl)

/-- The same e, or any other actual global endomorphism, reads chartwise as
its original restriction. This identifies rather than newly chooses its mark. -/
theorem globalSpec_tmul (b : B) (x : E ∅) :
    (globalSpec E res functorial glue positiveD flatTerm tail B (b ⊗ₜ[R] x)).val =
      b ⊗ₜ[R] sections E res x := rfl

#print axioms globalSpec
#print axioms globalSpec_tmul
end HigherReconstruction.FiniteCechArc.OriginalCover
