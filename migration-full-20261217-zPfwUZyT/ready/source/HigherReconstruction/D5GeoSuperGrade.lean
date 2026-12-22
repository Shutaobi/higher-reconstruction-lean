import HigherReconstruction.D5GeoSuperSheets

/-! Identification of each graded summand; no basis choices. -/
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
variable (F : MF S f m n) {i j k : ℤ}

def even (h : i%2=0) : E S m n →ₗ[K] (L K F).T :=
  (data K F).atom i ∘ₗ (β K).codRestrict _ (β_mem K h)

theorem even_mem (h : i%2=0) (x : E S m n) :
    even K F h x ∈ (L K F).W i :=
  (data K F).atom_mem i ⟨β K x,β_mem K h x⟩

theorem even_inj (h : i%2=0) : Function.Injective (even K F h) := by
  intro x y e
  have a : (⟨β K x,β_mem K h x⟩ : (data K F).V i) = ⟨β K y,β_mem K h y⟩ :=
    (data K F).inj i e
  exact β_inj K (congrArg Subtype.val a)

theorem even_onto (h : i%2=0) {x : (L K F).T} (hx : x ∈ (L K F).W i) :
    ∃ a, even K F h a=x := by
  obtain ⟨y,rfl⟩ := (show x ∈ (data K F).grade i from hx)
  obtain ⟨a,ha⟩ := β_onto K h (show y.val ∈ V K i from y.property)
  exact ⟨a,congrArg ((data K F).atom i) (Subtype.ext ha)⟩

def odd (h : i%2=1) : U S m n →ₗ[K] (L K F).T :=
  (data K F).atom i ∘ₗ (γ K).codRestrict _ (γ_mem K h)

theorem odd_mem (h : i%2=1) (x : U S m n) :
    odd K F h x ∈ (L K F).W i :=
  (data K F).atom_mem i ⟨γ K x,γ_mem K h x⟩

theorem odd_inj (h : i%2=1) : Function.Injective (odd K F h) := by
  intro x y e
  have a : (⟨γ K x,γ_mem K h x⟩ : (data K F).V i) = ⟨γ K y,γ_mem K h y⟩ :=
    (data K F).inj i e
  exact γ_inj K (congrArg Subtype.val a)

theorem odd_onto (h : i%2=1) {x : (L K F).T} (hx : x ∈ (L K F).W i) :
    ∃ a, odd K F h a=x := by
  obtain ⟨y,rfl⟩ := (show x ∈ (data K F).grade i from hx)
  obtain ⟨a,ha⟩ := γ_onto K h (show y.val ∈ V K i from y.property)
  exact ⟨a,congrArg ((data K F).atom i) (Subtype.ext ha)⟩

theorem even_one : even K F (i:=0) rfl (LinearMap.id,LinearMap.id)=1 :=
  (congrArg ((data K F).atom 0)
    (Subtype.ext (β_one (S:=S) (m:=m) (n:=n) K))).trans ((data K F).atom_one)

end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
