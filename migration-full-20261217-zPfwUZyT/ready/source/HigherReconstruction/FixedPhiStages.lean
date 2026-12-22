import HigherReconstruction.FixedPhiFirst
import HigherReconstruction.FixedPhiSpine

/-!
# Auditing the maps in Theorem 5.3

A raw edge is *not* assumed to be a quasi-isomorphism. We supply its
degree-zero algebra homomorphism and its cohomology maps in other degrees.
After the chosen identifications τ≤0 retains the negative degrees and P₁
retains degree −1, in both cases also retaining H⁰. Vanishing outside
these ranges and that these data arise from the asserted dg constructions
are interpretation inputs. This does not construct the COS adjunction.
-/

namespace HigherReconstruction.FixedPhi

section Generic

variable {k : Type*} [Field k] {I : Type*} {A : I → Type*} [∀ i, Ring (A i)]
    [∀ i, Algebra k (A i)] {H : I → ℤ → Type*}
    [∀ i n, AddCommGroup (H i n)] [∀ i n, Module k (H i n)]
    {E T P : I → I → Type*} {X Y : I} {First Full : Type*}

/-- H⁰ is modelled separately by an algebra map. Every other degree has a
linear map. Raw arrow types E are supplied by the given dg diagram. -/
structure Maps (k : Type*) [Field k] {I : Type*} (A : I → Type*)
    [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] (H : I → ℤ → Type*)
    [∀ i n, AddCommGroup (H i n)] [∀ i n, Module k (H i n)] (E : I → I → Type*) where
  base : ∀ i j, E i j → A i →ₐ[k] A j
  other : ∀ i j, E i j → ∀ n : ℤ, n ≠ 0 → H i n →ₗ[k] H j n

namespace Maps

variable (m : Maps k A H E)

def Qiso (keep : ℤ → Prop) {i j : I} (f : E i j) : Prop :=
  Function.Bijective (m.base i j f) ∧
    ∀ n hn, keep n → Function.Bijective (m.other i j f n hn)

abbrev Edges (keep : ℤ → Prop) (i j : I) := {f : E i j // m.Qiso keep f}
abbrev DG := m.Edges (fun _ ↦ True)
abbrev Connective := m.Edges (fun n ↦ n < 0)
abbrev FirstSection := m.Edges (fun n ↦ n = -1)

noncomputable def read (keep : ℤ → Prop) : Read k A (m.Edges keep) :=
  fun i j f ↦ AlgEquiv.ofBijective (m.base i j f.val) f.property.1

/-- Connectivity propagates along an arbitrary direction, since each
positive cohomology group is carried isomorphically to the next one. -/
theorem invariant (i j : I) (f : m.DG i j) :
    (∀ n : ℤ, 0 < n → Subsingleton (H i n)) ↔
    (∀ n : ℤ, 0 < n → Subsingleton (H j n)) := by
  have step (n : ℤ) (hn : 0 < n) : Subsingleton (H i n) ↔ Subsingleton (H j n) :=
    (Equiv.ofBijective _ (f.property.2 n (ne_of_gt hn) trivial)).subsingleton_congr
  exact ⟨fun h n hn ↦ (step n hn).mp (h n hn), fun h n hn ↦ (step n hn).mpr (h n hn)⟩

end Maps

/-- The raw dg functor and its canonical identifications on retained
cohomology. Preservation of quasi-isomorphisms is a consequence. -/
structure Trim (m : Maps k A H E) (t : Maps k A H T) (retained : ℤ → Prop) where
  raw : ∀ i j, E i j → T i j
  base_comm : ∀ i j f, t.base i j (raw i j f) = m.base i j f
  other_comm : ∀ i j f n hn, retained n → t.other i j (raw i j f) n hn = m.other i j f n hn

namespace Trim

variable {m : Maps k A H E} {t : Maps k A H T} {prev next : ℤ → Prop}
    (cut : Trim m t next) (le : ∀ n, next n → prev n)

include le in
theorem preserves {i j : I} {f : E i j} (h : m.Qiso prev f) :
    t.Qiso next (cut.raw i j f) := by
  constructor
  · rw [cut.base_comm]
    exact h.1
  · intro n hn hn'
    rw [cut.other_comm i j f n hn hn']
    exact h.2 n hn (le n hn')

def edge (i j : I) (f : m.Edges prev i j) : t.Edges next i j :=
  ⟨cut.raw i j f.val, cut.preserves le f.property⟩

theorem edge_comm (i j : I) (f : m.Edges prev i j) :
    t.read next i j (cut.edge le i j f) = m.read prev i j f := by
  apply AlgEquiv.ext
  intro x
  change t.base i j (cut.raw i j f.val) x = m.base i j f.val x
  rw [cut.base_comm]

end Trim

/-- Relative two-out-of-three, applied to q ∘ η. -/
theorem bijective_via_unit {X Y Z : Type*} (q : Y → Z) (η : X ≃ Y) (p : X ≃ Z)
    (comm : ∀ x, q (η x) = p x) : Function.Bijective q := by
  apply (Function.Bijective.of_comp_iff q η.bijective).mp
  have h : q ∘ η = p := funext comm
  rw [h]
  exact p.bijective

/-- COS input at cohomology level after identifying H*(Eᵢ) with H*(Qᵢ)
via pᵢ. No qᵢ is yet required to be a quasi-isomorphism. -/
structure UnitDiagram (m : Maps k A H E) (X Y : I) (fullH0 : Full → A X ≃ₐ[k] A Y) where
  U : I
  left : E U X
  right : Full → E U Y
  η : A X ≃ₐ[k] A U
  ηother : ∀ n : ℤ, n ≠ 0 → H X n ≃ₗ[k] H U n
  fullOther : Full → ∀ n : ℤ, n ≠ 0 → H X n ≃ₗ[k] H Y n
  base_left : ∀ x, m.base U X left (η x) = x
  base_right : ∀ g x, m.base U Y (right g) (η x) = fullH0 g x
  other_left : ∀ n hn x, m.other U X left n hn (ηother n hn x) = x
  other_right : ∀ g n hn x, m.other U Y (right g) n hn (ηother n hn x) = fullOther g n hn x

namespace UnitDiagram

variable {m : Maps k A H E} {fullH0 : Full → A X ≃ₐ[k] A Y}
  (d : UnitDiagram m X Y fullH0)

theorem left_qiso : m.Qiso (fun _ ↦ True) d.left := by
  constructor
  · exact bijective_via_unit _ d.η.toEquiv (Equiv.refl _) d.base_left
  · intro n hn _
    exact bijective_via_unit _ (d.ηother n hn).toEquiv (Equiv.refl _) (d.other_left n hn)

theorem right_qiso (g : Full) : m.Qiso (fun _ ↦ True) (d.right g) := by
  constructor
  · exact bijective_via_unit _ d.η.toEquiv (fullH0 g).toEquiv (d.base_right g)
  · intro n hn _
    exact bijective_via_unit _ (d.ηother n hn).toEquiv (d.fullOther g n hn).toEquiv
      (d.other_right g n hn)

end UnitDiagram

/-- Data still external to the algebraic audit. The full H⁰ map is read
from the restriction to the first section; the COS identities below are
required to agree with exactly this map. Transfer is for a *single* P₁
edge, not for arbitrary zigzags or the prescribed-map theorem. -/
structure Passage (m : Maps k A H E) (t : Maps k A H T) (p : Maps k A H P)
    (L : FirstModels k A) (X Y : I) (ρ : Full → First) where
  coordinates : First ≃ L.Iso X Y
  unit : UnitDiagram m X Y (fun g ↦ (coordinates (ρ g)).h0)
  nonpos_X : ∀ n : ℤ, 0 < n → Subsingleton (H X n)
  cut : Trim m t (fun n ↦ n < 0)
  project : Trim t p (fun n ↦ n = -1)
  transfer : ∀ i j, p.FirstSection i j → L.Iso i j
  transfer_comm : ∀ i j f, (transfer i j f).h0 = p.read (fun n ↦ n = -1) i j f

namespace Passage

variable {m : Maps k A H E} {t : Maps k A H T} {p : Maps k A H P}
  {L : FirstModels k A} {ρ : Full → First}
  (s : Passage m t p L X Y ρ)

noncomputable def stages :
    Stages k A X Y m.DG t.Connective p.FirstSection First Full where
  read := m.read (fun _ ↦ True)
  readT := t.read (fun n ↦ n < 0)
  readP := p.read (fun n ↦ n = -1)
  firstH0 := fun f ↦ (s.coordinates f).h0
  fullH0 := fun g ↦ (s.coordinates (ρ g)).h0
  restrict := ρ
  restrict_comm := fun _ ↦ rfl
  U := s.unit.U
  η := s.unit.η
  left := ⟨s.unit.left, s.unit.left_qiso⟩
  right := fun g ↦ ⟨s.unit.right g, s.unit.right_qiso g⟩
  left_comm := s.unit.base_left
  right_comm := s.unit.base_right
  nonpos := fun i ↦ ∀ n : ℤ, 0 < n → Subsingleton (H i n)
  nonpos_X := s.nonpos_X
  invariant := m.invariant
  cutEdge := fun i j _ _ ↦ s.cut.edge (fun _ _ ↦ trivial) i j
  cut_comm := fun i j _ _ ↦ s.cut.edge_comm (fun _ _ ↦ trivial) i j
  project := s.project.edge (fun n hn ↦ by omega)
  project_comm := s.project.edge_comm (fun n hn ↦ by omega)
  collapse := fun z ↦ s.coordinates.symm (L.fold s.transfer z)
  collapse_comm := L.collapse_comm s.transfer _ s.transfer_comm
    (fun f ↦ (s.coordinates f).h0) s.coordinates (fun _ ↦ rfl)

end Passage
end Generic

section Integrate

variable {k : Type*} [Field k] {I : Type*} {A : I → Type*} [∀ i, Ring (A i)]
    [∀ i, Algebra k (A i)] {H : I → ℤ → Type*}
    [∀ i n, AddCommGroup (H i n)] [∀ i n, Module k (H i n)]
    {E T P : I → I → Type*} {X Y : I} {Full S₁ S₂ : Type*}
    [DecidableEq S₁] [DecidableEq S₂] {Sections : ℕ → Type*}
    {m : Maps k A H E} {t : Maps k A H T} {p : Maps k A H P}
    {L : FirstModels k A} {ρ : Full → Sections 1}

/-- Fully connected version of the relative criterion, with no hypothesis
that the adjoint arrows are quasi-isomorphisms, no assumed preservation
of arbitrary zigzags and no assumed lift of a first-stage isomorphism. -/
theorem Passage.fixedPhi [Finite (MaximalSpectrum (L.C Y))]
    {O R ι : Type*} [CommRing O] [Ring R] [Algebra O R]
    [Module O (L.M Y)] [Fintype ι]
    (s : Passage m t p L X Y ρ)
    (frame : DualFrame (L.act Y) O R ι)
    (depth : Spine.Postnikov k 1 Sections Full S₁ S₂ ρ)
    (cy₁ : ∀ f i j, Spine.CYPair k (i = j) ((depth.compare f).source.ext i j))
    (cy₂ : ∀ f i j, Spine.CYPair k (i = j) ((depth.compare f).target.ext i j))
    (change : ∀ φ : A X ≃ₐ[k] A Y, Change (L.act X) (L.act Y) φ) :
    Spine.FixedCriterion (fun z : Zig m.DG X Y ↦ z.h0 (m.read (fun _ ↦ True)))
      (fun φ ↦ (change φ).transportEquiv)
      (cyclic (L.C X) ((L.act X).kappa (L.ternary X)))
      (cyclic (L.C Y) ((L.act Y).kappa (L.ternary Y))) :=
  fixedPhi_from_duality frame s.stages depth cy₁ cy₂ (L.ternary X) (L.ternary Y)
    s.coordinates (fun _ ↦ rfl) change

end Integrate

#print axioms Maps.invariant
#print axioms Trim.preserves
#print axioms UnitDiagram.left_qiso
#print axioms UnitDiagram.right_qiso
#print axioms Passage.stages
#print axioms Passage.fixedPhi

end HigherReconstruction.FixedPhi
