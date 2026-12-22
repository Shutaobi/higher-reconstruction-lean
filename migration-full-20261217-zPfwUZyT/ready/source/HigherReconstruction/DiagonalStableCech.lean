import HigherReconstruction.DiagonalCechExact
import HigherReconstruction.DiagonalEndLimit

/-!
# Stable Čech comparison by the direct system of dual Koszul complexes

The proof works over any commutative ring and any finite ordered tuple.
It proves the telescope augmentation and the ordinary direct-limit
augmentation by a kernel computation, without an abstract localization
or a derived-limit assumption. As each dual factor uses the +1 renumbering
on cochains, the target has exactly the same renumbering.
-/

namespace HigherReconstruction.DiagonalCech
noncomputable section
open DiagonalTower
universe u v w
variable {Λ : Type u} [CommRing Λ] (D : Cochain.{u,v} Λ) {J : Type w} (x : J → Λ)

def renumber : List J → Cochain.{u,v} Λ
  | [] => D
  | _ :: s => tail (renumber s)

def constant : Seq.{u,v} Λ where
  stage _ := D
  move _ _ _ := Chain.id D
  refl _ _ _ := rfl
  trans _ _ _ _ _ _ _ := rfl

def dualSystem : List J → Seq.{u,v} Λ
  | [] => constant D
  | i :: s => (dualSystem s).attach (x i)

def augment : (s : List J) → Projection (dualSystem D x s) (renumber D s)
  | [] => { leg := fun _ => Chain.id D, compatible := fun _ _ _ _ _ => rfl }
  | i :: s => (augment s).attach (x i)

def liftAction {c : Λ} (H : NullAction D c) (r : ℕ) :
    (s : List J) → NullAction ((dualSystem D x s).stage r) c
  | [] => H
  | i :: s => (liftAction H r s).lift ((x i)^(r+1))

theorem augment_onto (s : List J) (n : ℤ) :
    Function.Surjective (((augment D x s).leg 0).app n) := by
  induction s generalizing n with
  | nil => exact fun y => ⟨y,rfl⟩
  | cons i s ih => exact Projection.attach_onto (augment D x s) (x i) ih n

theorem augment_exact (H : ∀ i, NullAction D (x i)) (s : List J) :
    (augment D x s).EventuallyExact := by
  induction s with
  | nil =>
    intro i n z _ h0
    have hz : (z : D.X (n+1)) = 0 := h0
    exact ⟨i,le_rfl,0,by rw [map_zero]; exact hz.symm,map_zero _⟩
  | cons i s ih =>
    exact attach_exact (augment D x s) (x i) ih (fun j => liftAction D x (H i) j s)

theorem directLimit_cover (H : ∀ i, NullAction D (x i)) (s : List J) :
    Cover (augment D x s).toBase :=
  (augment D x s).cover (augment_onto D x s) (augment_exact D x H s)

theorem telescope_quasi (H : ∀ i, NullAction D (x i)) (s : List J) :
    Quasi (augment D x s).fromHocolim :=
  (augment D x s).hocolim_quasi (augment_onto D x s) (augment_exact D x H s)

open DiagonalEnd CompletedDiagonalFormal MvPowerSeries FormalDiagonalSubstitution

/-- In §2 the tuple is exactly z,y: neither 1−s nor u is a coordinate.
The object D and the coordinate homotopies are explicit inputs here. -/
theorem closed_point {k : Type u} {I : Type w} [Field k] [Fintype I]
    (D : Cochain.{max u w,v} (Coeff k I))
    (hz : ∀ i : I, NullAction D (z i)) (hy : ∀ i : I, NullAction D (y i)) :
    Quasi (augment D (fun i : I ⊕ I => X i) (axes I)).fromHocolim :=
  telescope_quasi D _ (fun i => by cases i with | inl j => exact hz j | inr j => exact hy j) _

#print axioms augment_exact
#print axioms directLimit_cover
#print axioms telescope_quasi
#print axioms closed_point

end
end HigherReconstruction.DiagonalCech

