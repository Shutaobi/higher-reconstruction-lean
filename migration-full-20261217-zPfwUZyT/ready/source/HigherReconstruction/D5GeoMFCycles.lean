import HigherReconstruction.D5GeoMFBlocks

/-! The cycle algebra as an actual subalgebra of block endomorphisms. -/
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

def cycles (K : Type u) [Field K] [Algebra K S] : Subalgebra K (Ambient S m n) where
  carrier := {z | ∃ a : F.ZE K, ∃ b : F.ZU K, pack (a.val,b.val)=z}
  zero_mem' := ⟨0,0,map_zero pack⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,g,rfl⟩
    exact ⟨a+c,b+g,map_add pack (a.val,b.val) (c.val,g.val)⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,g,rfl⟩
    exact ⟨F.zEE a c + F.zUU b g,F.zEU a g + F.zUE b c,
      (pack_mul a.val c.val b.val g.val).symm⟩
  algebraMap_mem' r := by
    refine ⟨r • F.unity K,0,?_⟩
    have e := (pack (S:=S) (m:=m) (n:=n)).map_smul_of_tower r
      ((LinearMap.id,LinearMap.id),0)
    rw [pack_one,← Algebra.algebraMap_eq_smul_one,Prod.smul_mk,smul_zero] at e
    exact e

def both (a : F.ZE K) (b : F.ZU K) : F.cycles K :=
  ⟨pack (a.val,b.val),⟨a,b,rfl⟩⟩

theorem both_add (a c : F.ZE K) (b g : F.ZU K) :
    F.both (a+c) (b+g)=F.both a b+F.both c g :=
  Subtype.ext (map_add pack (a.val,b.val) (c.val,g.val))

theorem both_mul (a c : F.ZE K) (b g : F.ZU K) :
    F.both a b * F.both c g = F.both (F.zEE a c + F.zUU b g) (F.zEU a g + F.zUE b c) :=
  Subtype.ext (pack_mul a.val c.val b.val g.val)

theorem both_one : F.both (F.unity K) 0=1 := Subtype.ext pack_one

theorem both_onto (z : F.cycles K) : ∃ a : F.ZE K, ∃ b : F.ZU K, F.both a b=z := by
  obtain ⟨a,b,e⟩ := z.property
  exact ⟨a,b,Subtype.ext e⟩

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
