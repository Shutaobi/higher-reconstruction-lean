import HigherReconstruction.HHBarCharDGCornerIso

noncomputable section
namespace HigherReconstruction.Characteristic.Corner.Transfer
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,v} k)
  {X : ℤ → Type v} [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
  (e : ∀ n, X n ≃ₗ[k] A.c.X n) {i j n : ℤ}

def d (n : ℤ) : X n →ₗ[k] X (n+1) :=
  (e (n+1)).symm.toLinearMap.comp ((A.c.d n).comp (e n).toLinearMap)

def m (h : i+j=n) : X i →ₗ[k] X j →ₗ[k] X n where
  toFun x := (e n).symm.toLinearMap.comp ((A.m h (e i x)).comp (e j).toLinearMap)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,map_add,LinearMap.add_apply]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,map_smul,LinearMap.smul_apply,
      RingHom.id_apply]

theorem d_apply (n : ℤ) (x : X n) :
    e (n+1) (d A e n x) = A.c.d n (e n x) := (e _).apply_symm_apply _

theorem m_apply (h : i+j=n) (x : X i) (y : X j) :
    e n (m A e h x y) = A.m h (e i x) (e j y) := (e _).apply_symm_apply _

def chain : Cochain.{u,v} k where
  X := X
  d := d A e
  dd n x := by
    apply (e _).injective
    rw [d_apply,d_apply,A.c.dd,map_zero]

def algebra : DiagonalDGA.Algebra.{u,v} k where
  c := chain A e
  m := m A e
  u := (e 0).symm A.u
  du := by
    apply (e _).injective
    change e (0+1) (d A e 0 ((e 0).symm A.u)) = e (0+1) 0
    rw [d_apply,LinearEquiv.apply_symm_apply,A.du,map_zero]
  unit {p} x := by
    constructor <;> apply (e p).injective
    · exact (m_apply A e _ _ _).trans (by rw [LinearEquiv.apply_symm_apply,(A.unit _).1])
    · exact (m_apply A e _ _ _).trans (by rw [LinearEquiv.apply_symm_apply,(A.unit _).2])
  assoc {p q r n t} a b x y z := by
    apply (e t).injective
    change e t (m A e b (m A e a x y) z) = e t (m A e (show p+(q+r)=t by omega) x (m A e rfl y z))
    rw [m_apply A e b,m_apply A e a,m_apply A e,m_apply A e,A.assoc]
  leibniz {p q n} h x y := by
    apply (e (n+1)).injective
    change e _ (d A e _ (m A e h x y)) =
      e _ (m A e (show p+1+q=n+1 by omega) (d A e _ x) y +
        twist p (m A e (show p+(q+1)=n+1 by omega) x (d A e _ y)))
    rw [d_apply,m_apply,A.leibniz,map_add,m_apply,d_apply]
    unfold twist
    split <;> simp only [map_neg,m_apply,d_apply]

def iso : Iso (algebra A e) A where
  eq := e
  d n x := (d_apply A e n x).symm
  mul h x y := m_apply A e h x y
  one := (e _).apply_symm_apply _

#print axioms iso
end HigherReconstruction.Characteristic.Corner.Transfer
