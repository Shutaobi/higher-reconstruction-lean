import HigherReconstruction.HHBarCharUpperProbe

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

/-! Underlying complex of a triangular dg algebra. We keep the two
diagonal projections and the off-diagonal homotopy as actual terms,
so that no invariance under a derived replacement is needed. -/

namespace Bridge
variable {C D E : Cochain.{u,v} A}

def up (E : Cochain.{u,v} A) (n : ℤ) : E.X n ≃ₗ[A] E.X (n+1-1) :=
  (show n=n+1-1 by omega) ▸ LinearEquiv.refl A (E.X n)

theorem up_d (E : Cochain.{u,v} A) (n : ℤ) (x : E.X n) :
    atD E (n+1-1) (n+1) (by omega) (up E n x) = E.d n x := by
  have h (r : ℤ) (e : n=r) :
      atD E r (n+1) (by omega) ((show E.X n ≃ₗ[A] E.X r from e ▸ LinearEquiv.refl A (E.X n)) x) = E.d n x := by
    subst r; rfl
  exact h _ (by omega)

abbrev Box (C D E : Cochain.{u,v} A) (n : ℤ) := C.X n × D.X n × E.X (n-1)

variable (a : Chain C E) (b : Chain D E)
def delta (n : ℤ) : Box C D E n →ₗ[A] Box C D E (n+1) where
  toFun x := (C.d n x.1,D.d n x.2.1,
    up E n (a.app n x.1 - b.app n x.2.1 - atD E (n-1) n (by omega) x.2.2))
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,map_sub,Prod.mk_add_mk]
    congr 2
    abel
  map_smul' k x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,Prod.smul_mk,
      map_sub,smul_sub]

theorem d_z (n : ℤ) (x : Box C D E n) :
    (delta a b n x).2.2 =
      up E n (a.app n x.1 - b.app n x.2.1 - atD E (n-1) n (by omega) x.2.2) := rfl

theorem d_zero {n : ℤ} {x : Box C D E n} :
    delta a b n x = 0 ↔ C.d n x.1 = 0 ∧ D.d n x.2.1 = 0 ∧
      a.app n x.1 - b.app n x.2.1 = atD E (n-1) n (by omega) x.2.2 := by
  change (_,_,up E n _) = (0,0,0) ↔ _
  rw [Prod.mk.injEq,Prod.mk.injEq,map_eq_zero_iff _ (up E n).injective,sub_eq_zero]

theorem atD_sq (E : Cochain.{u,v} A) (n : ℤ) (x : E.X (n-1)) :
    E.d n (atD E (n-1) n (by omega) x) = 0 := by
  obtain ⟨r,rfl⟩ : ∃ r, n=r+1 := ⟨n-1,by omega⟩
  have h (j : ℤ) (e : j+1=r+1) (y : E.X j) :
      E.d (r+1) (atD E j (r+1) e y) = 0 := by
    obtain ⟨rfl⟩ : j=r := by omega
    exact E.dd _ _
  exact h _ _ _

def box : Cochain.{u,v} A where
  X := Box C D E
  d := delta a b
  dd n x := by
    refine (d_zero a b).mpr ⟨C.dd _ _,D.dd _ _,?_⟩
    rw [d_z,up_d,map_sub,map_sub,atD_sq,sub_zero, a.comm,b.comm]
    rfl

def fst : Chain (box a b) C where
  app _ := LinearMap.fst _ _ _
  comm _ _ := rfl

def snd : Chain (box a b) D where
  app _ := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
  comm _ _ := rfl

#print axioms box
end Bridge


end Characteristic.Upper
end HigherReconstruction
