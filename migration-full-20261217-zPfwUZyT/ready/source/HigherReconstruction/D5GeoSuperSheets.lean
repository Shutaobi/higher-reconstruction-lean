import HigherReconstruction.D5GeoSuperBlocks

/-! Actual integer-graded endomorphism dg algebra of an MF pair. -/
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

def V (i : ℤ) : Submodule K (Ambient S m n) :=
  if i%2=0 then LinearMap.range (β K) else LinearMap.range (γ K)

theorem β_mem {i : ℤ} (h : i%2=0) (x : E S m n) : β K x ∈ V K i :=
  by rw [V,if_pos h];exact ⟨x,rfl⟩
theorem γ_mem {i : ℤ} (h : i%2=1) (x : U S m n) : γ K x ∈ V K i :=
  by rw [V,if_neg (by omega : i%2≠0)];exact ⟨x,rfl⟩
theorem β_onto {i : ℤ} (h : i%2=0) {x : Ambient S m n} (hx : x ∈ V K i) :
    ∃ a, β K a=x := by rw [V,if_pos h] at hx;exact hx
theorem γ_onto {i : ℤ} (h : i%2=1) {x : Ambient S m n} (hx : x ∈ V K i) :
    ∃ a, γ K a=x := by rw [V,if_neg (by omega : i%2≠0)] at hx;exact hx

theorem product {i j : ℤ} {x y : Ambient S m n} (hx : x ∈ V K i) (hy : y ∈ V K j) :
    x*y ∈ V K (i+j) := by
  rcases Int.emod_two_eq_zero_or_one i with e|e
  · obtain ⟨a,rfl⟩ := β_onto K e hx
    rcases Int.emod_two_eq_zero_or_one j with h|h
    · obtain ⟨b,rfl⟩ := β_onto K h hy
      rw [ββ]; exact β_mem K (by omega) _
    · obtain ⟨b,rfl⟩ := γ_onto K h hy
      rw [βγ]; exact γ_mem K (by omega) _
  · obtain ⟨a,rfl⟩ := γ_onto K e hx
    rcases Int.emod_two_eq_zero_or_one j with h|h
    · obtain ⟨b,rfl⟩ := β_onto K h hy
      rw [γβ]; exact γ_mem K (by omega) _
    · obtain ⟨b,rfl⟩ := γ_onto K h hy
      rw [γγ]; exact β_mem K (by omega) _

variable (F : MF S f m n)

def data : Data K (Ambient S m n) where
  V := V K
  one := by rw [← β_one K];exact β_mem K rfl _
  mul hx hy := product K hx hy
  D := deriv K (γ K F.block)
  shift := by
    intro i x hx
    rcases Int.emod_two_eq_zero_or_one i with e|e
    · obtain ⟨a,rfl⟩ := β_onto K e hx
      rw [δβ K F e];exact γ_mem K (by omega) _
    · obtain ⟨a,rfl⟩ := γ_onto K e hx
      rw [δγ K F e];exact β_mem K (by omega) _
  sq := by
    intro i x hx
    rcases Int.emod_two_eq_zero_or_one i with e|e
    · obtain ⟨a,rfl⟩ := β_onto K e hx
      rw [δβ K F e,δγ K F (i:=i+1) (by omega),F.de,map_zero]
    · obtain ⟨a,rfl⟩ := γ_onto K e hx
      rw [δγ K F e,δβ K F (i:=i+1) (by omega),F.ed,map_zero]
  rule := fun _ _ => Unroll.Leibniz _ _ _ _ _

def L : HigherReconstruction.HHPrimitive.COS.AlgebraDG K := (data K F).dg


end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
