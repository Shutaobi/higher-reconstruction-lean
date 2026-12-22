import HigherReconstruction.D5GeoMFCutExact

/-! The four signed Leibniz identities on endomorphism cochains. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

variable (F : MF S f m n)

theorem e_ee (a b : E S m n) : F.e (ee a b) = ue (F.e a) b + eu a (F.e b) := by
  apply Prod.ext <;> apply LinearMap.ext <;> intro x <;>
    simp [e,ee,eu,ue]

theorem d_eu (a : E S m n) (b : U S m n) : F.d (eu a b) = uu (F.e a) b + ee a (F.d b) := by
  apply Prod.ext <;> apply LinearMap.ext <;> intro x <;>
    simp [d,e,ee,eu,ue,uu] <;> abel

theorem d_ue (a : U S m n) (b : E S m n) : F.d (ue a b) = ee (F.d a) b - uu a (F.e b) := by
  apply Prod.ext <;> apply LinearMap.ext <;> intro x <;>
    simp [d,e,ee,eu,ue,uu] <;> abel

theorem e_uu (a b : U S m n) : F.e (uu a b) = eu (F.d a) b - ue a (F.d b) := by
  apply Prod.ext <;> apply LinearMap.ext <;> intro x <;>
    simp [d,e,eu,ue,uu] <;> abel

abbrev ZE (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] := (F.chain K).flip.Z
abbrev ZU (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] := (F.chain K).Z

theorem e_z (a : F.ZE K) : F.e a.val=0 := a.property
theorem d_z (a : F.ZU K) : F.d a.val=0 := a.property

def zEE (a b : F.ZE K) : F.ZE K := ⟨ee a.val b.val,by
  change F.e (ee a.val b.val)=0
  rw [e_ee,e_z,e_z]
  simp [ue,eu]⟩

def zEU (a : F.ZE K) (b : F.ZU K) : F.ZU K := ⟨eu a.val b.val,by
  change F.d (eu a.val b.val)=0
  rw [d_eu,e_z,d_z]
  simp [uu,ee]⟩

def zUE (a : F.ZU K) (b : F.ZE K) : F.ZU K := ⟨ue a.val b.val,by
  change F.d (ue a.val b.val)=0
  rw [d_ue,d_z,e_z]
  simp [ee,uu]⟩

def zUU (a b : F.ZU K) : F.ZE K := ⟨uu a.val b.val,by
  change F.e (uu a.val b.val)=0
  rw [e_uu,d_z,d_z]
  simp [eu,ue]⟩

def unity (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] : F.ZE K :=
  ⟨(LinearMap.id,LinearMap.id),by
    change F.e (LinearMap.id,LinearMap.id)=0
    simp [e,ue,eu]⟩

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
