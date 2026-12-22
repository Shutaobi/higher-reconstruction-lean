import HigherReconstruction.DiagonalBRTVSYStalkGenericNormalize

/-!
# Linear raw coface reads and multi-additive packed word evaluations

The row lift retains the actual source and target stages and the exact
raw coface formula. It is linear in the cochain and in the last stalk
vector. The packed-word laws make raw tuple updates explicit.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericLinear

open scoped BigOperators TensorProduct

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private def letterInsert (M : Coh R) (n : ℕ) :
    R →ₗ[k] stage k M n →ₗ[k] stage k M (n + 1) :=
  (TensorProduct.mk k (Reduced k R) (stage k M n)).comp
    (LinearMap.range (Algebra.linearMap k R)).mkQ

theorem insert_add (M : Coh R) (n : ℕ) (r s : R) :
    GenericRaw.insert k M n (r + s) = GenericRaw.insert k M n r + GenericRaw.insert k M n s :=
  (letterInsert k M n).map_add r s

theorem insert_smul (M : Coh R) (n : ℕ) (c : k) (r : R) :
    GenericRaw.insert k M n (c • r) = c • GenericRaw.insert k M n r :=
  (letterInsert k M n).map_smul c r

theorem pack_update_add (M : Coh R) (x : stage k M 0) :
    ∀ (n : ℕ) (w : Fin n → R) (i : Fin n) (r s : R),
      GenericRaw.pack k M n (Function.update w i (r + s)) x =
        GenericRaw.pack k M n (Function.update w i r) x +
        GenericRaw.pack k M n (Function.update w i s) x := by
  intro n
  induction n with
  | zero =>
      intro _ i
      exact Fin.elim0 i
  | succ n ih =>
      intro w
      refine Fin.consCases (P := fun v : Fin (n + 1) → R => ∀ (i : Fin (n + 1)) (r s : R),
        GenericRaw.pack k M (n + 1) (Function.update v i (r + s)) x =
          GenericRaw.pack k M (n + 1) (Function.update v i r) x +
          GenericRaw.pack k M (n + 1) (Function.update v i s) x) ?_ w
      intro a v i r s
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.update_cons_zero, GenericRaw.pack_cons, insert_add, LinearMap.add_apply]
      | succ i =>
          simp only [← Fin.cons_update, GenericRaw.pack_cons]
          rw [ih v i r s, map_add]

theorem pack_update_smul (M : Coh R) (x : stage k M 0) :
    ∀ (n : ℕ) (w : Fin n → R) (i : Fin n) (c : k) (r : R),
      GenericRaw.pack k M n (Function.update w i (c • r)) x =
        c • GenericRaw.pack k M n (Function.update w i r) x := by
  intro n
  induction n with
  | zero =>
      intro _ i
      exact Fin.elim0 i
  | succ n ih =>
      intro w
      refine Fin.consCases (P := fun v : Fin (n + 1) → R => ∀ (i : Fin (n + 1)) (c : k) (r : R),
        GenericRaw.pack k M (n + 1) (Function.update v i (c • r)) x =
          c • GenericRaw.pack k M (n + 1) (Function.update v i r) x) ?_ w
      intro a v i c r
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.update_cons_zero, GenericRaw.pack_cons, insert_smul, LinearMap.smul_apply]
      | succ i =>
          simp only [← Fin.cons_update, GenericRaw.pack_cons]
          rw [ih v i c r, map_smul]

/-- Fixed raw tuple read, linear both in the cochain and in the last
stalk vector. Only the letter coordinates remain to be bundled. -/
def cochainAt (n t : ℕ) (w : Fin (n + 1) → R) :
    GenericRaw.RowAt k M N n t →ₗ[k] (stage k M 0 →ₗ[k] stage k N t) :=
  -( (LinearMap.llcomp k (stage k M 0) (stage k N t) (stage k N t)
      (StalkStages.acts k N t (w 0))).comp
      (LinearMap.lcomp k (stage k N t) (GenericRaw.pack k M n (Fin.tail w)))) +
    (∑ i : Fin n, GenericRaw.eps k i.val •
      LinearMap.lcomp k (stage k N t) (GenericRaw.pack k M n (GenericRaw.merge n i w))) +
    GenericRaw.eps k n • LinearMap.lcomp k (stage k N t) (GenericRaw.actedWord k M n w)

theorem cochainAt_apply (n t : ℕ) (g : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    cochainAt k n t w g x = GenericRaw.raw k n t g w x := by
  show cochainAt k n t w g x =
    -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M n (Fin.tail w) x))) +
      (∑ i : Fin n, GenericRaw.eps k i.val • g (GenericRaw.pack k M n (GenericRaw.merge n i w) x)) +
      GenericRaw.eps k n • g (GenericRaw.actedWord k M n w x)
  simp only [cochainAt, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply]

theorem cochainAt_add (n t : ℕ) (g h : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    GenericRaw.raw k n t (g + h) w x = GenericRaw.raw k n t g w x + GenericRaw.raw k n t h w x := by
  simp only [← cochainAt_apply, map_add, LinearMap.add_apply]

theorem cochainAt_smul (n t : ℕ) (c : k) (g : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    GenericRaw.raw k n t (c • g) w x = c • GenericRaw.raw k n t g w x := by
  simp only [← cochainAt_apply, map_smul, LinearMap.smul_apply]

#print axioms pack_update_add
#print axioms pack_update_smul
#print axioms cochainAt_apply
#print axioms cochainAt_add
#print axioms cochainAt_smul

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericLinear
end
