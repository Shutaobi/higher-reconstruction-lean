import HigherReconstruction.D5GeoPointFibre

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment
namespace MovOriginalPiece
universe u v w

/-- Degree n in the ij block means the span of actual length-n words, not a
partition of a basis chosen from dimensions. Noncomposable words vanish by
the marked idempotents; allowing them changes no subspace. -/
def lengthBlock22 {K : Type u} [Field K] {P : Type v} [Ring P] [Algebra K P]
    (e : V → P) (a : Edge → P) (i j : V) (n : ℕ) : Submodule K P :=
  Submodule.span K {z | ∃ w : List Edge, w.length = n ∧
    z = e i * (w.map a).prod * e j}

/-- A map respecting vertices and arrows identifies the images of the
actual path-length submodules, without any surjectivity, dimension, chosen
grading, or Hilbert-series assumption. -/
theorem lengthBlock_map22 {K : Type u} [Field K] {P : Type v} {Q : Type w}
    [Ring P] [Ring Q] [Algebra K P] [Algebra K Q]
    (f : P →ₐ[K] Q) (e : V → P) (a : Edge → P) (e' : V → Q) (a' : Edge → Q)
    (he : ∀ i, f (e i) = e' i) (ha : ∀ b, f (a b) = a' b)
    (i j : V) (n : ℕ) :
    (lengthBlock22 e a i j n).map f.toLinearMap = lengthBlock22 e' a' i j n := by
  have prod_read (l : List Edge) : f (l.map a).prod = (l.map a').prod := by
    induction l with
    | nil => exact map_one f
    | cons b l ih =>
      change f (a b * (l.map a).prod) = a' b * (l.map a').prod
      rw [map_mul, ha b, ih]
  have read (l : List Edge) :
      f (e i * (l.map a).prod * e j) = e' i * (l.map a').prod * e' j := by
    simp only [map_mul, he, prod_read]
  unfold lengthBlock22
  rw [Submodule.map_span]
  apply congrArg (Submodule.span K)
  ext z
  constructor
  · rintro ⟨v, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, read l⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨e i * (l.map a).prod * e j, ⟨l, hl, rfl⟩, read l⟩


section
open Edge Disk GenericDoubleRoot Singular Affine Transfer FiniteQuotient
attribute [local instance] Transfer.Fibre.residue Disk.Ordered.scalars
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type u} [Field K] [CharZero K] {P : Type u} [Ring P] [Algebra K P]
    (D : Diagram (0 : Weyl.Vec K) P) (p : Presented D)

/-- The algebra equivalence with the particular zero fibre, built in both
directions from ordinary initiality. There is no assumption about an
isomorphism, numerical dimensions, or independently chosen labelling. -/
def ordinaryZeroIso22 : P ≃ₐ[K] Transfer.Fibre.Spec (0 : K) := by
  let E := Transfer.Fibre.arrows (0 : K)
  let q : Presented E := Transfer.Fibre.presented (0 : K)
  let f : P →ₐ[K] Transfer.Fibre.Spec (0 : K) := p.lift E q.one
  let g : Transfer.Fibre.Spec (0 : K) →ₐ[K] P := q.lift D p.one
  have fe (i : V) : f (D.E i) = E.E i := p.lift_e E q.one i
  have fa (a : Edge) : f (D.X a) = E.X a := p.lift_a E q.one a
  have ge (i : V) : g (E.E i) = D.E i := q.lift_e D p.one i
  have ga (a : Edge) : g (E.X a) = D.X a := q.lift_a D p.one a
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply q.ext
    · intro i
      change f (g (E.E i)) = E.E i
      rw [ge i, fe i]
    · intro a
      change f (g (E.X a)) = E.X a
      rw [ga a, fa a]
  · apply p.ext
    · intro i
      change g (f (D.E i)) = D.E i
      rw [fe i, ge i]
    · intro a
      change g (f (D.X a)) = D.X a
      rw [fa a, ga a]

omit [CharZero K] in
/-- Both directions carry the *literal* path-length spaces between the
same labelled blocks. In particular the bivalent idempotent is E 1,
not E 2, and the chosen arrows are not permuted. -/
theorem ordinaryZeroRead22 :
    let E := Transfer.Fibre.arrows (0 : K)
    let e := ordinaryZeroIso22 D p
    (∀ i, e (D.E i) = E.E i) ∧
    (∀ a, e (D.X a) = E.X a) ∧
    (∀ i j n, (lengthBlock22 (K := K) D.E D.X i j n).map e.toLinearMap =
      lengthBlock22 (K := K) E.E E.X i j n) ∧
    (∀ i j n, (lengthBlock22 (K := K) E.E E.X i j n).map e.symm.toLinearMap =
      lengthBlock22 (K := K) D.E D.X i j n) := by
  let E := Transfer.Fibre.arrows (0 : K)
  let q : Presented E := Transfer.Fibre.presented (0 : K)
  let e := ordinaryZeroIso22 D p
  have fe (i : V) : e (D.E i) = E.E i := p.lift_e E q.one i
  have fa (a : Edge) : e (D.X a) = E.X a := p.lift_a E q.one a
  have ge (i : V) : e.symm (E.E i) = D.E i := q.lift_e D p.one i
  have ga (a : Edge) : e.symm (E.X a) = D.X a := q.lift_a D p.one a
  exact ⟨fe, fa, lengthBlock_map22 e.toAlgHom D.E D.X E.E E.X fe fa,
    lengthBlock_map22 e.symm.toAlgHom E.E E.X D.E D.X ge ga⟩
end

section
open Disk GenericDoubleRoot Singular Affine
open Disk.Ordered
attribute [local instance] Transfer.Fibre.residue Disk.Ordered.scalars

/-- The degree-n span on the actual surface point is the image of the
same e_i/arrow words on the original disk, under the actual FZFibre map. -/
theorem fibreProjectionLength22 {K : Type u} [Field K] [CharZero K]
    (c : K) (i j : V) (n : ℕ) :
    (lengthBlock22 (K := K)
      (diagram (ideal K) (Weyl.diskArc c)).E
      (diagram (ideal K) (Weyl.diskArc c)).X i j n).map
      (Transfer.Fibre.proj c).toLinearMap =
    lengthBlock22 (K := K) (Transfer.Fibre.arrows c).E
      (Transfer.Fibre.arrows c).X i j n :=
  lengthBlock_map22 (Transfer.Fibre.proj c) _ _ _ _
    (fun _ => rfl) (fun _ => rfl) i j n
end

#print axioms ordinaryZeroIso22
#print axioms ordinaryZeroRead22
#print axioms fibreProjectionLength22
end MovOriginalPiece
end HigherReconstruction.D5Contact.Formal.Geometry.Moment
