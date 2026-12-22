import HigherReconstruction.D5GeoMFLeibniz

/-!
Block matrices on F₀ ⊕ F₁. This realizes the two parities as
complementary subsets of an associative endomorphism ring.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

abbrev Ambient (S : Type u) [CommRing S] (m n : ℕ) :=
  Module.End S ((Fin n → S) × (Fin m → S))

def pack : E S m n × U S m n →ₗ[S] Ambient S m n where
  toFun x := (x.1.1.coprod x.2.2).prod (x.2.1.coprod x.1.2)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp <;> abel
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> simp [smul_add]

theorem pack_apply (a : E S m n) (b : U S m n) (x : Fin n → S) (y : Fin m → S) :
    pack (a,b) (x,y)=(a.1 x + b.2 y, b.1 x+a.2 y) := rfl

theorem pack_injective : Function.Injective (pack (S:=S) (m:=m) (n:=n)) := by
  rintro ⟨a,b⟩ ⟨c,g⟩ h
  have l (x : Fin n → S) : a.1 x=c.1 x ∧ b.1 x=g.1 x := by
    simpa only [pack_apply,map_zero,add_zero,Prod.mk.injEq] using
      DFunLike.congr_fun h (x,0)
  have r (x : Fin m → S) : b.2 x=g.2 x ∧ a.2 x=c.2 x := by
    simpa only [pack_apply,map_zero,zero_add,Prod.mk.injEq] using
      DFunLike.congr_fun h (0,x)
  exact Prod.ext
    (Prod.ext (LinearMap.ext fun x => (l x).1) (LinearMap.ext fun x => (r x).2))
    (Prod.ext (LinearMap.ext fun x => (l x).2) (LinearMap.ext fun x => (r x).1))

theorem pack_mul (a c : E S m n) (b g : U S m n) :
    pack (a,b) * pack (c,g) = pack (ee a c+uu b g,eu a g+ue b c) := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rw [Module.End.mul_apply,pack_apply,pack_apply,pack_apply]
  apply Prod.ext <;> simp [ee,eu,ue,uu] <;> abel

theorem pack_one :
    pack (S:=S) (m:=m) (n:=n) ((LinearMap.id,LinearMap.id),0) = 1 := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rw [pack_apply]
  simp

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
