import HigherReconstruction.DiagonalDualRows
import HigherReconstruction.DiagonalEnrichedExternal

/-!
# Underlying chain isomorphisms for the shifted Čech indexing
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ] {C D : Cochain.{u,v} Λ} {b : ℤ}

def Wire.id (C : Cochain.{u,v} Λ) : Wire C C 0 where
  app n t e := by
    obtain ⟨rfl⟩ : n=t := by omega
    exact LinearMap.id
  iso n t e := by
    obtain ⟨rfl⟩ : n=t := by omega
    exact Function.bijective_id
  comm n t e x := by
    obtain ⟨rfl⟩ : n=t := by omega
    rfl

def Wire.later (w : Wire C D b) : Wire C (tail D) (b+1) where
  app n t e := w.app (n+1) t (by omega)
  iso n t e := w.iso (n+1) t (by omega)
  comm n t e z := w.comm (n+1) t (by omega) z

end
end HigherReconstruction.DiagonalEnriched

namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open FormalDiagonalHessian DiagonalDual DiagonalRight DiagonalCurved DiagonalRect DiagonalWeights
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M]
open DiagonalTower DiagonalCech DiagonalEnriched
variable {D : Cochain.{u,u} A} {b : ℤ}
    (V : Object A (Periodic A) M p) (a : A) (U : Probe A p)
    (w : Wire (hom U.obj V) D b)

def doubled (n t : ℤ) (e : n+(b+1)=t) :
    (hom U.obj (addAxis V a)).X t →ₗ[A] (factor D a).X n :=
  ((w.app (n+1) t (by omega)).comp (upper V a U t)).prod
    ((w.app n (n+b) rfl).comp (lower V a U t (n+b) (by omega)))

theorem doubled_iso (n t : ℤ) (e : n+(b+1)=t) :
    Function.Bijective (doubled V a U w n t e) := by
  have p := w.iso (n+1) t (by omega)
  have q := w.iso n (n+b) rfl
  have h := rows_iso V a U t (n+b) (by omega)
  constructor
  · intro x y he
    exact h.injective (Prod.ext (p.injective (congrArg Prod.fst he))
      (q.injective (congrArg Prod.snd he)))
  · intro z
    obtain ⟨x,hx⟩ := p.surjective z.1
    obtain ⟨y,hy⟩ := q.surjective z.2
    obtain ⟨k,hk⟩ := h.surjective (x,y)
    change (upper V a U t k,lower V a U t (n+b) (by omega) k) = (x,y) at hk
    exact ⟨k,Prod.ext ((congrArg (w.app (n+1) t (by omega)) (Prod.mk.inj hk).1).trans hx)
      ((congrArg (w.app n (n+b) rfl) (Prod.mk.inj hk).2).trans hy)⟩

theorem doubled_snd (n t : ℤ) (e : n+(b+1)=t)
    (m : ℤ) (h : n+b=m) (x : (hom U.obj (addAxis V a)).X t) :
    (doubled V a U w n t e x).2 = w.app n m h (lower V a U t m (by omega) x) := by
  subst m
  rfl

def addWire : Wire (hom U.obj (addAxis V a)) (factor D a) (b+1) where
  app := doubled V a U w
  iso := doubled_iso V a U w
  comm n t e z := by
    obtain ⟨rfl⟩ : n+b+1=t := by omega
    apply Prod.ext
    · change D.d (n+1) (w.app (n+1) (n+b+1) (by omega) (upper V a U _ z)) =
        w.app (n+1+1) (n+b+1+1) (by omega) (upper V a U _ _)
      rw [w.comm,upper_d]
    · change a • w.app (n+1) (n+b+1) (by omega) (upper V a U _ z) -
        D.d n (w.app n (n+b) rfl (lower V a U _ _ _ z)) = _
      rw [doubled_snd _ _ _ _ _ _ _ (n+b+1) (by omega),lower_d,w.comm,
        map_sub,map_smul]

#print axioms Wire.id
#print axioms addWire
end
end HigherReconstruction.DiagonalDualProbe
