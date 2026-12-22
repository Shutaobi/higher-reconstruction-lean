import HigherReconstruction.HHCOSPathMap

/-!
# Transport of both prescribed labels along specified strict edge equivalences

Conjugating paths does not choose a new H⁰ label or an independent H⁻¹ map.
The pair of endpoint changes is the same in the two equations.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
universe u
variable {k : Type u} [Field k] {X Y X' Y' : AlgebraDG k}
  (a : Edge X X') (b : Edge Y Y')

def move (p : Zigzag X Y) : Zigzag X' Y' :=
  (((Zigzag.nil X').bwd a).concat p).fwd b

def pull (p : Zigzag X' Y') : Zigzag X Y :=
  (((Zigzag.nil X).fwd a).concat p).bwd b

theorem move_eval (p : Zigzag X Y) (i : ℤ) (h : H X i) :
    (move a b p).equiv i (a.equiv i h) = b.equiv i (p.equiv i h) := by
  rw [move,Zigzag.equiv_fwd,Zigzag.concat_equiv,Zigzag.equiv_bwd,Zigzag.equiv_nil]
  simp

theorem pull_eval (p : Zigzag X' Y') (i : ℤ) (h : H X i) :
    b.equiv i ((pull a b p).equiv i h) = p.equiv i (a.equiv i h) := by
  rw [pull,Zigzag.equiv_bwd,Zigzag.concat_equiv,Zigzag.equiv_fwd,Zigzag.equiv_nil]
  simp

variable {R S R' S' : Type u} [Ring R] [Ring S] [Ring R'] [Ring S']
  [Algebra k R] [Algebra k S] [Algebra k R'] [Algebra k S']
  {r : H X 0 → R} {s : H Y 0 → S} {r' : H X' 0 → R'} {s' : H Y' 0 → S'}
  (φ : R ≃ₐ[k] S) (α : R ≃ₐ[k] R') (β : S ≃ₐ[k] S')
  (left : ∀ h, r' (a.equiv 0 h) = α (r h)) (right : ∀ h, s' (b.equiv 0 h) = β (s h))

include left right in
theorem move_zero (p : Zigzag X Y) (h : ∀ z, s (p.equiv 0 z) = φ (r z)) (z : H X' 0) :
    s' ((move a b p).equiv 0 z) = (α.symm.trans (φ.trans β)) (r' z) := by
  obtain ⟨x,rfl⟩ := (a.equiv 0).surjective z
  rw [move_eval,left,right,h]
  simp

include left right in
theorem pull_zero (p : Zigzag X' Y')
    (h : ∀ z, s' (p.equiv 0 z) = (α.symm.trans (φ.trans β)) (r' z)) (z : H X 0) :
    s ((pull a b p).equiv 0 z) = φ (r z) := by
  apply β.injective
  rw [← right,pull_eval,h,left]
  simp

include left right in
theorem change_zero :
    (∃ p : Zigzag X Y, ∀ z, s (p.equiv 0 z) = φ (r z)) ↔
    (∃ p : Zigzag X' Y', ∀ z, s' (p.equiv 0 z) = (α.symm.trans (φ.trans β)) (r' z)) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨move a b p,move_zero a b φ α β left right p h⟩
  · rintro ⟨p,h⟩
    exact ⟨pull a b p,pull_zero a b φ α β left right p h⟩

variable {M N M' N' : Type u} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M'] [AddCommGroup N'] [Module k M] [Module k N]
  [Module k M'] [Module k N'] {i : ℤ} {m : M → H X i} {n : N → H Y i}
  {m' : M' → H X' i} {n' : N' → H Y' i}
  (ψ : M → N) (α₁ : M ≃ₗ[k] M') (β₁ : N ≃ₗ[k] N')
  (l : ∀ h, a.equiv i (m h) = m' (α₁ h)) (r₁ : ∀ h, b.equiv i (n h) = n' (β₁ h))

include left right l r₁ in
theorem change_both :
    (∃ p : Zigzag X Y, (∀ z, s (p.equiv 0 z) = φ (r z)) ∧
      ∀ h, n (ψ h) = p.equiv i (m h)) ↔
    (∃ p : Zigzag X' Y', (∀ z, s' (p.equiv 0 z) = (α.symm.trans (φ.trans β)) (r' z)) ∧
      ∀ h, n' (β₁ (ψ (α₁.symm h))) = p.equiv i (m' h)) := by
  constructor
  · rintro ⟨p,h,g⟩
    refine ⟨move a b p,move_zero a b φ α β left right p h,?_⟩
    intro t
    obtain ⟨u,rfl⟩ := α₁.surjective t
    rw [α₁.symm_apply_apply,← r₁,← l,g,move_eval]
  · rintro ⟨p,h,g⟩
    refine ⟨pull a b p,pull_zero a b φ α β left right p h,?_⟩
    intro t
    apply (b.equiv i).injective
    rw [r₁,pull_eval,l,← g,α₁.symm_apply_apply]

#print axioms change_zero
#print axioms change_both
end HigherReconstruction.HHPrimitive.COS

