import HigherReconstruction.DiagonalSignedInsert
import HigherReconstruction.DiagonalWalkLinear

/-! The actual single insertion in the signed brace commutes with a
strict full dg restriction. The inserted value retains its true degree. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {A : L.Embedding M}
variable {x y z d : S} {p q n m₀ : ℤ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

def insertionTerm31 (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) : (L.hom x z).X n :=
  Slot f v w (by omega) (g u rfl)

theorem insertionSlot_regrade31 (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) (e : u.deg+(q+1)=m₀)
    (hs : v.deg+(m₀-1+w.deg)+(p+1)=n) :
    Slot f v w hs (g u e) = insertionTerm31 f g v u w h := by
  subst m₀
  rfl

namespace Fits
variable {f : TermsAt L (p+1)} {F : TermsAt M (p+1)} {g : TermsAt L (q+1)} {G : TermsAt M (q+1)}
variable (H : Fits A f F) (J : Fits A g G)
include H J

theorem map_insertion31 (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) :
    A.push x z n (insertionTerm31 f g v u w h) =
      insertionTerm31 F G (v.map A) (u.map A) (w.map A)
        (by rw [deg_map,deg_map,deg_map]; exact h) := by
  unfold insertionTerm31
  rw [H.slot,J]
  exact insertionSlot_regrade31 F G (v.map A) (u.map A) (w.map A)
    (by rw [deg_map,deg_map,deg_map]; exact h) (by rw [deg_map])
    (by rw [deg_map,deg_map]; omega)
end Fits

#print axioms insertionSlot_regrade31
#print axioms Fits.map_insertion31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
