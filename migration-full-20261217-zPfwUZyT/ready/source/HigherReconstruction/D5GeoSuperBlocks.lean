import HigherReconstruction.D5GeoMFBlocks
import HigherReconstruction.D5GeoSuperDerivative

/-! Pure block inclusions of the two parity components. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

namespace Roll
open Unroll
variable (K)

def β : E S m n →ₗ[K] Ambient S m n :=
  (pack.comp (LinearMap.inl S _ _)).restrictScalars K

def γ : U S m n →ₗ[K] Ambient S m n :=
  (pack.comp (LinearMap.inr S _ _)).restrictScalars K

theorem β_inj : Function.Injective (β (S:=S) (m:=m) (n:=n) K) := by
  intro x y h
  exact congrArg Prod.fst (pack_injective (show pack (x,0)=pack (y,0) from h))
theorem γ_inj : Function.Injective (γ (S:=S) (m:=m) (n:=n) K) := by
  intro x y h
  exact congrArg Prod.snd (pack_injective (show pack (0,x)=pack (0,y) from h))

theorem β_one : β (S:=S) (m:=m) (n:=n) K (LinearMap.id,LinearMap.id) = 1 := pack_one

theorem ββ (x y : E S m n) : β K x * β K y = β K (ee x y) := by
  change pack (x,0) * pack (y,0)=pack (ee x y,0)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl

theorem βγ (x : E S m n) (y : U S m n) : β K x * γ K y = γ K (eu x y) := by
  change pack (x,0) * pack (0,y)=pack (0,eu x y)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl

theorem γβ (x : U S m n) (y : E S m n) : γ K x * β K y = γ K (ue x y) := by
  change pack (0,x) * pack (y,0)=pack (0,ue x y)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl

theorem γγ (x y : U S m n) : γ K x * γ K y = β K (uu x y) := by
  change pack (0,x) * pack (0,y)=pack (uu x y,0)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl

variable (F : MF S f m n)
theorem δβ {i : ℤ} (h : i%2=0) (x : E S m n) :
    deriv K (γ K F.block) i (β K x) = γ K (F.e x) := by
  rw [deriv_even _ h,γβ,βγ,← map_sub]
  rfl

theorem δγ {i : ℤ} (h : i%2=1) (x : U S m n) :
    deriv K (γ K F.block) i (γ K x) = β K (F.d x) := by
  rw [deriv_odd _ h,γγ,γγ,← map_add]
  rfl

end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
