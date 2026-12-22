import HigherReconstruction.D5GeoMFCut

/-!
Cutting by the time parameter gives a short exact sequence on the
cochains themselves. Entries need not be square or have equal size.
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

variable (F : MF S f m n) (D : Disk K S T)

theorem cutU_surj : Function.Surjective (cutU (n:=n) (m:=m) D) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := D.onHom_onto n m x
  obtain ⟨b,hb⟩ := D.onHom_onto m n y
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem cutE_surj : Function.Surjective (cutE (n:=n) (m:=m) D) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := D.onHom_onto n n x
  obtain ⟨b,hb⟩ := D.onHom_onto m m y
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem cutU_ker (x : U S m n) : cutU D x=0 ↔ ∃ y, D.t • y=x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (D.onHom_ker n m x.1).mp (congrArg Prod.fst h)
    obtain ⟨b,hb⟩ := (D.onHom_ker m n x.2).mp (congrArg Prod.snd h)
    exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro ⟨y,rfl⟩
    exact Prod.ext ((D.onHom_ker n m _).mpr ⟨y.1,rfl⟩)
      ((D.onHom_ker m n _).mpr ⟨y.2,rfl⟩)

theorem cutE_ker (x : E S m n) : cutE D x=0 ↔ ∃ y, D.t • y=x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (D.onHom_ker n n x.1).mp (congrArg Prod.fst h)
    obtain ⟨b,hb⟩ := (D.onHom_ker m m x.2).mp (congrArg Prod.snd h)
    exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro ⟨y,rfl⟩
    exact Prod.ext ((D.onHom_ker n n _).mpr ⟨y.1,rfl⟩)
      ((D.onHom_ker m m _).mpr ⟨y.2,rfl⟩)

def short : Reduction (F.chain K) ((D.reduce F).chain K) where
  t := F.times D
  r := F.cut D
  inj := fun _ _ h => Prod.ext (D.onHom_inj _ _ (congrArg Prod.fst h))
    (D.onHom_inj _ _ (congrArg Prod.snd h))
  inj' := fun _ _ h => Prod.ext (D.onHom_inj _ _ (congrArg Prod.fst h))
    (D.onHom_inj _ _ (congrArg Prod.snd h))
  onto := cutU_surj D
  onto' := cutE_surj D
  ker := cutU_ker D
  ker' := cutE_ker D

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
