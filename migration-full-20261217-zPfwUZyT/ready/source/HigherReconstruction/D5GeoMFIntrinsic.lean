import HigherReconstruction.D5GeoMFEmbed
import HigherReconstruction.D5GeoMFModels

/-!
The marked even classes determine a folded algebra on the canonical
cohomology quotient. Both the odd space and its multiplication here are
constructed, not definitions made on the stable ring.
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

open Odd
variable {F : MF S f m n} {R : Type u} [Ring R] [Algebra K R]
namespace Even
variable (P : F.Even K R)

def fold : Fold K R (F.Coh K) where
  i := P.incl
  inj := P.incl_inj
  B := LinearMap.range (F.qU K)
  split w := by
    obtain ⟨a,b,h⟩ := F.q_split w
    exact ⟨P.classes.q a,F.qU K b,⟨b,rfl⟩,by rw [P.incl_apply,h]⟩
  disjoint := by
    rintro x ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := P.classes.onto x
    rw [P.incl_apply] at hb
    exact (P.classes.zero _).mpr ((F.qE_zero _).mp (F.q_disjoint _ _ hb.symm))
  left := by
    rintro x _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := P.classes.onto x
    exact ⟨F.zEU a b,by rw [P.incl_apply,F.q_eu]⟩
  right := by
    rintro _ ⟨b,rfl⟩ x
    obtain ⟨a,rfl⟩ := P.classes.onto x
    exact ⟨F.zUE b a,by rw [P.incl_apply,F.q_ue]⟩
  pair := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨P.classes.q (F.zUU a b),by rw [P.incl_apply,F.q_uu]⟩

def odd : Classes (F.chain K) P.fold.B where
  q := (F.qU K).rangeRestrict
  onto := by
    rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := (show ∃ a, F.qU K a=x from hx)
    exact ⟨a,Subtype.ext ha⟩
  zero z := by
    rw [← Subtype.val_inj]
    exact F.qU_zero z

def models : Models F P.fold where
  even := P.classes
  odd := P.odd
  one := P.one
  prodEE := P.mul
  prodEU a b := by
    apply Subtype.ext
    change F.qU K (F.zEU a b)=P.incl (P.classes.q a)*F.qU K b
    rw [P.incl_apply,F.q_eu]
  prodUE a b := by
    apply Subtype.ext
    change F.qU K (F.zUE a b)=F.qU K a*P.incl (P.classes.q b)
    rw [P.incl_apply,F.q_ue]
  prodUU a b := by
    change P.incl (P.classes.q (F.zUU a b))=F.qU K a*F.qU K b
    rw [P.incl_apply,F.q_uu]

theorem model_even (a : F.ZE K) : P.models.even.q a=P.classes.q a := rfl
theorem model_odd (b : F.ZU K) : (P.models.odd.q b).val=F.qU K b := rfl

end Even

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
