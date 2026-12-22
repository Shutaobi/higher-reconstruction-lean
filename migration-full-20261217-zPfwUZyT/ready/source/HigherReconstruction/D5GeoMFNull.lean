import HigherReconstruction.D5GeoMFCycles
import HigherReconstruction.D5GeoMFQuotient

/-!
The two-sided ideal of null-homotopic block maps. Left products use
the parity sign on the odd part of the closed multiplier.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 95000

namespace MF

variable (F : MF S f m n)

theorem null_left (a : F.ZE K) (b : F.ZU K) (x : U S m n) (y : E S m n) :
    pack (F.d (eu a.val x-ue b.val y),F.e (ee a.val y-uu b.val x)) =
      (F.both a b).val * pack (F.d x,F.e y) := by
  change _ = pack (a.val,b.val) * pack (F.d x,F.e y)
  rw [pack_mul,map_sub,map_sub,d_eu,d_ue,e_ee,e_uu,e_z,d_z]
  simp [ee,eu,ue,uu]

theorem null_right (a : F.ZE K) (b : F.ZU K) (x : U S m n) (y : E S m n) :
    pack (F.d (ue x a.val+eu y b.val),F.e (uu x b.val+ee y a.val)) =
      pack (F.d x,F.e y) * (F.both a b).val := by
  change _ = pack (F.d x,F.e y) * pack (a.val,b.val)
  rw [pack_mul,map_add,map_add,d_ue,d_eu,e_uu,e_ee,e_z,d_z]
  simp [ee,eu,ue,uu]

def nulls (K : Type u) [Field K] [Algebra K S] : Ideal (F.cycles K) where
  carrier := {z | ∃ (x : U S m n) (y : E S m n), pack (F.d x,F.e y)=z.val}
  zero_mem' := ⟨0,0,by rw [map_zero,map_zero];exact map_zero pack⟩
  add_mem' := by
    rintro r s ⟨x,y,h⟩ ⟨u,v,g⟩
    refine ⟨x+u,y+v,?_⟩
    rw [map_add,map_add]
    exact (map_add pack (F.d x,F.e y) (F.d u,F.e v)).trans (congrArg₂ (· + ·) h g)
  smul_mem' := by
    rintro z r ⟨x,y,h⟩
    obtain ⟨a,b,rfl⟩ := F.both_onto z
    exact ⟨_,_,(F.null_left a b x y).trans (congrArg (_ * ·) h)⟩

instance nulls_two (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] :
    (F.nulls K).IsTwoSided where
  mul_mem_of_left := by
    rintro r z ⟨x,y,h⟩
    obtain ⟨a,b,rfl⟩ := F.both_onto z
    exact ⟨_,_,(F.null_right a b x y).trans (congrArg (· * _) h)⟩

abbrev Coh (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] :=
  modIdeal (A:=↥(F.cycles K)) (F.nulls K)

def cls (K : Type u) [Field K] [Algebra K S] :=
  projection (A:=↥(F.cycles K)) K (F.nulls K)

theorem cls_zero (a : F.ZE K) (b : F.ZU K) :
    F.cls K (F.both a b)=0 ↔ (∃ x, F.d x=a.val) ∧ (∃ y, F.e y=b.val) := by
  rw [cls,projection_zero]
  constructor
  · rintro ⟨x,y,h⟩
    have e : (F.d x,F.e y)=(a.val,b.val) := pack_injective h
    exact ⟨⟨x,congrArg Prod.fst e⟩,⟨y,congrArg Prod.snd e⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨x,y,by rw [hx,hy];rfl⟩

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
