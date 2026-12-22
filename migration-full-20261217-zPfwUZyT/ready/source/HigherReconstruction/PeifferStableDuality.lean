import HigherReconstruction.PeifferARDuality
import HigherReconstruction.PeifferGeometricParameter

/-! # Reindexing the AR input at an independently computed stable endomorphism algebra

The stable Hom comparison is supplied at B, not at A. Only the known
algebra isomorphism and the precomposition of the coefficient actions
are used here. The two independent proofs of quotient membership and
T-linearity are applied in PeifferStableIW.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
universe u
variable {k R A B M : Type u} [Field k] [Ring R] [Algebra (O k) R]
  [Algebra k R] [IsScalarTower k (O k) R]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M]


def pull (e : B ≃ₐ[k] A) (b : FixedPhi.Actions k k A M) :
    FixedPhi.Actions k k B M where
  L := b.L.comp e.toLinearMap
  R := LinearMap.mk₂ k (fun x a => b.R x (e a))
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)
  L_one x := by change b.L (e 1) x = x; rw [map_one,b.L_one]
  R_one x := by change b.R x (e 1) = x; rw [map_one,b.R_one]
  L_mul a c x := by change b.L (e (a*c)) x = _; rw [map_mul,b.L_mul]; rfl
  R_mul x a c := by change b.R x (e (a*c)) = _; rw [map_mul,b.R_mul]; rfl
  LR a x c := b.LR (e a) x (e c)
  L_c t a x := b.L_c t (e a) x
  R_c t x a := b.R_c t x (e a)

theorem pull_left (e : B ≃ₐ[k] A) (b : FixedPhi.Actions k k A M) (a : B) (x : M) :
    (pull e b).left a x = b.left (e a) x := rfl

theorem pull_right (e : B ≃ₐ[k] A) (b : FixedPhi.Actions k k A M) (x : M) (a : B) :
    (pull e b).right x a = b.right x (e a) := rfl

def Parameter.relabel (F : Parameter k B R) (e : B ≃ₐ[k] A) :
    Parameter k A R where
  q := F.q.comp e.symm.toAlgHom
  onto := F.onto.comp e.symm.surjective
  small := by
    let V := LinearMap.ker (F.q.comp e.symm.toAlgHom).toLinearMap
    let f : V →ₗ[k] LinearMap.ker F.q.toLinearMap :=
      (e.symm.toLinearMap.comp V.subtype).codRestrict _ fun x => x.property
    haveI := F.small
    exact Module.Finite.of_injective f fun x y h =>
      Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  g := e.toAlgHom.toRingHom.comp F.g
  scalar a := by
    change F.q (e.symm (e (F.g a))) = _
    rw [e.symm_apply_apply,F.scalar]
  I := F.I
  basis := F.basis

def Series.Pack.relabel (F : Series.Pack k B) (e : B ≃ₐ[k] A) : Series.Pack k A where
  R := F.R
  chart := F.chart.relabel e

namespace Chart
variable {F : Parameter k B R} {C : Chart k R} {b : FixedPhi.Actions k k A M}

def Duality.relabel (e : B ≃ₐ[k] A) (d : Duality F C (pull e b)) :
    Duality (F.relabel e) C b where
  V := d.V
  stable := pull e.symm d.stable
  booth := d.booth
  booth_left a x := by
    have eq := d.booth_left (e.symm a) x
    rw [pull_left,e.apply_symm_apply] at eq
    exact eq
  booth_right x a := by
    have eq := d.booth_right x (e.symm a)
    rw [pull_right,e.apply_symm_apply] at eq
    exact eq
  iw43 := d.iw43
  D := d.D
  ext := d.ext
  iw := d.iw
  iw_onto := d.iw_onto
  iw_ker := d.iw_ker
  iw_left a x := d.iw_left (e.symm a) x
  iw_right x a := d.iw_right x (e.symm a)
  E := d.E
  seed := d.seed
  ld := d.ld
  ld_left := d.ld_left
  ld_right := d.ld_right

theorem Duality.relabel_pairing (e : B ≃ₐ[k] A) (d : Duality F C (pull e b)) (x : M) :
    (d.relabel e).pairing x = d.pairing x := rfl

#print axioms Duality.relabel
#print axioms Duality.relabel_pairing
end Chart
end HigherReconstruction.ResidueDual

