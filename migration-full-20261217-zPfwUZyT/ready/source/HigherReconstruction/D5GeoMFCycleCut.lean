import HigherReconstruction.D5GeoMFLeibniz

/-! The endomorphism complex specializes multiplicatively on both parities. -/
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

theorem cut_unity :
    (F.cut D).flip.cycles (F.unity K)=(D.reduce F).unity K :=
  Subtype.ext (Prod.ext (D.onHom_id n) (D.onHom_id m))

theorem cut_zEE (a b : F.ZE K) :
    (F.cut D).flip.cycles (F.zEE a b) =
      (D.reduce F).zEE ((F.cut D).flip.cycles a) ((F.cut D).flip.cycles b) :=
  Subtype.ext (cut_ee D a.val b.val)

theorem cut_zEU (a : F.ZE K) (b : F.ZU K) :
    (F.cut D).cycles (F.zEU a b) =
      (D.reduce F).zEU ((F.cut D).flip.cycles a) ((F.cut D).cycles b) :=
  Subtype.ext (cut_eu D a.val b.val)

theorem cut_zUE (a : F.ZU K) (b : F.ZE K) :
    (F.cut D).cycles (F.zUE a b) =
      (D.reduce F).zUE ((F.cut D).cycles a) ((F.cut D).flip.cycles b) :=
  Subtype.ext (cut_ue D a.val b.val)

theorem cut_zUU (a b : F.ZU K) :
    (F.cut D).flip.cycles (F.zUU a b) =
      (D.reduce F).zUU ((F.cut D).cycles a) ((F.cut D).cycles b) :=
  Subtype.ext (cut_uu D a.val b.val)

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
