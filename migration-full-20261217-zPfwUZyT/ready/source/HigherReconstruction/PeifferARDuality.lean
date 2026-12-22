import HigherReconstruction.PeifferChart

/-! # External geometric comparisons in §5.2 and their internal composite

B is a concrete coefficient bimodule with actions b. The fields record
the k-linear, functorial content used from Booth (periodicity), IW
(4.3, 3.7(1)) and local duality (0AAK). They do not assert the existence
of an equivariant map B ≃ Ω nor that the threefold hypotheses imply the
applicability of those external results. The latter is still geometric.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


open Matlis
namespace Chart
variable {A M : Type u} [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Algebra k R] [IsScalarTower k (O k) R]
  (F : Parameter k A R) (C : Chart k R) (b : FixedPhi.Actions k k A M)

structure Duality where
  /-- The stable Hom(M,M[1]) at the geometric input. -/
  V : Type u
  [addV : AddCommGroup V]
  [vecV : Module k V]
  [baseV : Module C.T V]
  [towerV : IsScalarTower k C.T V]
  stable : FixedPhi.Actions k k A V
  booth : M ≃ₗ[k] V
  booth_left : ∀ a x, booth (b.left a x) = stable.left a (booth x)
  booth_right : ∀ x a, booth (b.right x a) = stable.right (booth x) a
  /-- IW 4.3: no finite-length part, in elementwise form. -/
  iw43 : ∀ n (x : V), x ∈ layer (IsLocalRing.maximalIdeal C.T) V n → x = 0
  /-- The Ext²(red A,T) term of IW; the actions are contravariant. -/
  D : Type u
  [addD : AddCommGroup D]
  [vecD : Module k D]
  ext : FixedPhi.Actions k k R D
  /-- IW 3.7(1) stated as a surjection known to have m-torsion kernel. -/
  iw : V →ₗ[k] D
  iw_onto : Function.Surjective iw
  iw_ker : ∀ x, iw x = 0 → ∃ n, x ∈ layer (IsLocalRing.maximalIdeal C.T) V n
  iw_left : ∀ a x, iw (stable.left a x) = ext.left (F.q a) (iw x)
  iw_right : ∀ x a, iw (stable.right x a) = ext.right (iw x) (F.q a)
  /-- Injective hull and local duality, with functoriality on the two multiplications. -/
  E : Type u
  [addE : AddCommGroup E]
  [vecE : Module k E]
  [baseE : Module C.T E]
  [towerE : IsScalarTower k C.T E]
  [injectiveE : Module.Injective C.T E]
  seed : Seed k (IsLocalRing.maximalIdeal C.T) E
  ld : D ≃ₗ[k] (C.H →ₗ[C.T] E)
  ld_left : ∀ a x, ld (ext.left a x) = (ld x).comp (C.rhs a)
  ld_right : ∀ x a, ld (ext.right x a) = (ld x).comp (C.lhs a)

attribute [instance] Duality.addV Duality.vecV Duality.baseV Duality.towerV
  Duality.addD Duality.vecD Duality.addE Duality.vecE Duality.baseE
  Duality.towerE Duality.injectiveE

namespace Duality
variable {F C b} (d : Duality F C b)

theorem iw_injective : Function.Injective d.iw := by
  intro x y h
  obtain ⟨n,hn⟩ := d.iw_ker (x-y) (by rw [map_sub,h,sub_self])
  exact sub_eq_zero.mp (d.iw43 n _ hn)

def ar : M ≃ₗ[k] d.D :=
  d.booth.trans (LinearEquiv.ofBijective d.iw ⟨d.iw_injective,d.iw_onto⟩)

theorem ar_left (a : A) (x : M) : d.ar (b.left a x) = d.ext.left (F.q a) (d.ar x) := by
  change d.iw (d.booth (b.left a x)) = _
  rw [d.booth_left,d.iw_left]
  rfl

theorem ar_right (x : M) (a : A) : d.ar (b.right x a) = d.ext.right (d.ar x) (F.q a) := by
  change d.iw (d.booth (b.right x a)) = _
  rw [d.booth_right,d.iw_right]
  rfl

def pairing : M ≃ₗ[k] (C.H →ₗ[k] k) :=
  (d.ar.trans d.ld).trans
    (d.seed.comparison (Residue.of_surjective C.residue) C.torsion)

theorem pairing_left (a : A) (x : M) (h : C.H) :
    d.pairing (b.left a x) h = d.pairing x (C.rhs (F.q a) h) := by
  change d.seed.ell (d.ld (d.ar (b.left a x)) h) = _
  rw [d.ar_left,d.ld_left]
  rfl

theorem pairing_right (x : M) (a : A) (h : C.H) :
    d.pairing (b.right x a) h = d.pairing x (C.lhs (F.q a) h) := by
  change d.seed.ell (d.ld (d.ar (b.right x a)) h) = _
  rw [d.ar_right,d.ld_right]
  rfl

#print axioms ar
#print axioms pairing
#print axioms pairing_left
#print axioms pairing_right
end Duality
end Chart
end HigherReconstruction.ResidueDual

