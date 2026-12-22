import HigherReconstruction.DiagonalBRTVSYStalkGenericLinear
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Coordinate multilinearity of the actual raw stalk coface

The accepted head-peeling recurrence is used without replacing any
cochain, word or action. The resulting multilinear map has an actual
linear map out of the stalk as its value. It does not yet descend.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericMultilinear

open scoped BigOperators TensorProduct

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private theorem raw_nil (t : ℕ) (g : GenericRaw.RowAt k M N 0 t)
    (w : Fin 1 → R) (x : stage k M 0) :
    GenericRaw.raw k 0 t g w x =
      -(StalkStages.acts k N t (w 0) (g x)) + g (action k M (w 0) x) := by
  change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M 0 (Fin.tail w) x))) +
    (∑ i : Fin 0, GenericRaw.eps k i.val • g (GenericRaw.pack k M 0 (GenericRaw.merge 0 i w) x)) +
    GenericRaw.eps k 0 • g (GenericRaw.actedWord k M 0 w x) = _
  simp only [GenericRaw.pack, GenericRaw.actedWord, LinearMap.id_apply, Fin.sum_univ_zero,
    add_zero, GenericRaw.eps_zero, one_smul]

private theorem onHead_add (n t : ℕ) (g : GenericRaw.RowAt k M N (n + 1) t) (r s : R) :
    GenericNormalize.onHead k n t g (r + s) =
      GenericNormalize.onHead k n t g r + GenericNormalize.onHead k n t g s := by
  simp only [GenericNormalize.onHead, GenericLinear.insert_add, LinearMap.comp_add]

private theorem onHead_smul (n t : ℕ) (g : GenericRaw.RowAt k M N (n + 1) t) (c : k) (r : R) :
    GenericNormalize.onHead k n t g (c • r) = c • GenericNormalize.onHead k n t g r := by
  simp only [GenericNormalize.onHead, GenericLinear.insert_smul, LinearMap.comp_smul]

omit [CommRing R] in
private theorem head_update_succ {n : ℕ} (v : Fin (n + 1) → R) (i : Fin n) (r : R) :
    Function.update v i.succ r 0 = v 0 :=
  Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)) r v

theorem raw_update_add (t : ℕ) (x : stage k M 0) :
    ∀ (n : ℕ) (g : GenericRaw.RowAt k M N n t) (w : Fin (n + 1) → R)
      (i : Fin (n + 1)) (r s : R),
      GenericRaw.raw k n t g (Function.update w i (r + s)) x =
        GenericRaw.raw k n t g (Function.update w i r) x +
          GenericRaw.raw k n t g (Function.update w i s) x := by
  intro n
  induction n with
  | zero =>
      intro g w i r s
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp only [raw_nil, Function.update_self, map_add, LinearMap.add_apply]
      abel
  | succ n ih =>
      intro g w
      refine Fin.consCases (P := fun v : Fin (n + 2) → R => ∀ (i : Fin (n + 2)) (r s : R),
        GenericRaw.raw k (n + 1) t g (Function.update v i (r + s)) x =
          GenericRaw.raw k (n + 1) t g (Function.update v i r) x +
          GenericRaw.raw k (n + 1) t g (Function.update v i s) x) ?_ w
      intro a v i r s
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.update_cons_zero, GenericNormalize.raw_cons, onHead_add,
            GenericLinear.cochainAt_add, add_mul, GenericLinear.insert_add, map_add, LinearMap.add_apply]
          abel
      | succ i =>
          simp only [← Fin.cons_update, GenericNormalize.raw_cons]
          rw [ih (GenericNormalize.onHead k n t g a) v i r s]
          cases i using Fin.cases with
          | zero =>
              simp only [GenericLinear.pack_update_add, Fin.tail_update_zero, Function.update_self,
                mul_add, GenericLinear.insert_add, map_add, LinearMap.add_apply]
              abel
          | succ i =>
              simp only [GenericLinear.pack_update_add, Fin.tail_update_succ, head_update_succ, map_add]
              abel

theorem raw_update_smul (t : ℕ) (x : stage k M 0) :
    ∀ (n : ℕ) (g : GenericRaw.RowAt k M N n t) (w : Fin (n + 1) → R)
      (i : Fin (n + 1)) (c : k) (r : R),
      GenericRaw.raw k n t g (Function.update w i (c • r)) x =
        c • GenericRaw.raw k n t g (Function.update w i r) x := by
  intro n
  induction n with
  | zero =>
      intro g w i c r
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp only [raw_nil, Function.update_self, map_smul, LinearMap.smul_apply, smul_add, smul_neg]
  | succ n ih =>
      intro g w
      refine Fin.consCases (P := fun v : Fin (n + 2) → R => ∀ (i : Fin (n + 2)) (c : k) (r : R),
        GenericRaw.raw k (n + 1) t g (Function.update v i (c • r)) x =
          c • GenericRaw.raw k (n + 1) t g (Function.update v i r) x) ?_ w
      intro a v i c r
      cases i using Fin.cases with
      | zero =>
          have hm : (c • r) * v 0 = c • (r * v 0) := by
            simp only [Algebra.smul_def, mul_assoc]
          simp only [Fin.update_cons_zero, GenericNormalize.raw_cons, onHead_smul, hm,
            GenericLinear.cochainAt_smul, GenericLinear.insert_smul, map_smul, LinearMap.smul_apply,
            smul_add, smul_sub, smul_neg]
      | succ i =>
          simp only [← Fin.cons_update, GenericNormalize.raw_cons]
          rw [ih (GenericNormalize.onHead k n t g a) v i c r]
          cases i using Fin.cases with
          | zero =>
              have hm : a * (c • r) = c • (a * r) := by
                simp only [Algebra.smul_def]
                exact mul_left_comm a (algebraMap k R c) r
              simp only [GenericLinear.pack_update_smul, Fin.tail_update_zero, Function.update_self,
                hm, GenericLinear.insert_smul, map_smul, LinearMap.smul_apply, smul_add, smul_sub, smul_neg]
          | succ i =>
              simp only [GenericLinear.pack_update_smul, Fin.tail_update_succ, head_update_succ,
                map_smul, smul_add, smul_sub, smul_neg]

/-- The actual raw coface, bundled as a multilinear map with values in
linear maps from the original stalk. -/
def rawMulti (n t : ℕ) (g : GenericRaw.RowAt k M N n t) :
    MultilinearMap k (fun _ : Fin (n + 1) => R) (stage k M 0 →ₗ[k] stage k N t) :=
  MultilinearMap.mk' (fun w => GenericLinear.cochainAt k n t w g)
    (fun w i r s => LinearMap.ext fun x => by
      simpa only [LinearMap.add_apply, GenericLinear.cochainAt_apply] using
        raw_update_add k t x n g w i r s)
    (fun w i c r => LinearMap.ext fun x => by
      simpa only [LinearMap.smul_apply, GenericLinear.cochainAt_apply] using
        raw_update_smul k t x n g w i c r)

theorem rawMulti_pure (n t : ℕ) (g : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    rawMulti k n t g w x = GenericRaw.raw k n t g w x :=
  GenericLinear.cochainAt_apply k n t g w x

theorem rawMulti_kills (n t : ℕ) (g : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (i : Fin (n + 1)) (c : k) :
    rawMulti k n t g (Function.update w i (algebraMap k R c)) = 0 := by
  apply LinearMap.ext
  intro x
  rw [rawMulti_pure, LinearMap.zero_apply]
  exact GenericNormalize.raw_unit k t c n g (Function.update w i (algebraMap k R c)) x i (by simp)

#print axioms raw_update_add
#print axioms raw_update_smul
#print axioms rawMulti_pure
#print axioms rawMulti_kills

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericMultilinear
end
