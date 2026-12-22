import HigherReconstruction.DiagonalSignedInsert

/-! The literal single insertion and its exact output degree,
before any naturality assertion on full restrictions. -/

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

#print axioms insertionTerm31
#print axioms insertionSlot_regrade31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
