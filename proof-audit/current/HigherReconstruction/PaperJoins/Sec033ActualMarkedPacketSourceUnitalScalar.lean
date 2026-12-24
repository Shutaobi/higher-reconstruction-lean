import HigherReconstruction.PaperJoins.Sec033ActualMarkedPacketScalarTransport
import HigherReconstruction.PaperJoins.Sec033ActualRelativeFoldPreservesStrictUnits

/-! Strict source unitality is reflected and preserved by every
coefficient-field embedding on the SAME m, as are the period shifts
and the two literal strict actual Koszul row maps. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
open HigherReconstruction.BarMarked HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open scoped Classical
variable {k K A : Type*} [Field k] [Field K]
set_option maxHeartbeats 800000

theorem rowChange_smul33 (ι : k →+* K) (a : k) (x : Letters k A) :
    rowChange ι A (a • x)=ι a • rowChange ι A x := by
  apply Finsupp.ext
  intro i
  exact map_mul ι a (x i)

theorem unital_change_iff33 (ι : k →+* K) (g : A→ℤ) (u : A) (m : Ops k A) :
    Unital g u (ops ι m) ↔ Unital g u m := by
  constructor
  · intro h
    refine ⟨h.degree,?_,?_,?_,?_⟩
    · apply row_inj ι
      rw [map_zero]
      exact h.closed
    · intro a
      apply row_inj ι
      rw [map_neg,row_single,map_one]
      exact h.left a
    · intro a
      apply row_inj ι
      rw [rowChange_smul33,row_single,sign_change,map_one]
      exact h.right a
    · intro w hw hn
      apply row_inj ι
      rw [map_zero]
      exact h.higher w hw hn
  · intro h
    refine ⟨h.degree,?_,?_,?_,?_⟩
    · change rowChange ι A (m [u])=0
      rw [h.closed,map_zero]
    · intro a
      change rowChange ι A (m [u,a])=_
      rw [h.left,map_neg,row_single,map_one]
    · intro a
      change rowChange ι A (m [a,u])=_
      rw [h.right,rowChange_smul33,row_single,sign_change,map_one]
    · intro w hw hn
      change rowChange ι A (m w)=0
      rw [h.higher w hw hn,map_zero]

variable {e : Bool} {I B : Type*} [Fintype I] [Fintype B] {J : ℤ→Type} [∀ n,Fintype (J n)]
namespace Packet

structure StrictPeriodMarked33 (D : Packet k I B e J)
    (sigma : ℤ→Sigma J→Sigma J) (u : Sigma J) : Prop where
  marked : D.PeriodMarked33 sigma u
  sourceUnit : Unital (susp J) u D.m

omit [(n : ℤ) → Fintype (J n)] in
theorem strictPeriodMarked_change_iff33 (D : Packet k I B e J)
    (sigma : ℤ→Sigma J→Sigma J) (u : Sigma J) (ι : k →+* K) :
    (D.change ι).StrictPeriodMarked33 sigma u ↔ D.StrictPeriodMarked33 sigma u := by
  constructor
  · intro h
    exact ⟨(periodMarked_change_iff33 D sigma u ι).mp h.marked,
      (unital_change_iff33 ι (susp J) u D.m).mp h.sourceUnit⟩
  · intro h
    exact ⟨(periodMarked_change_iff33 D sigma u ι).mpr h.marked,
      (unital_change_iff33 ι (susp J) u D.m).mpr h.sourceUnit⟩

theorem transport_strictPeriodMarked33 (D : Packet k I B e J)
    (h : D.Valid) (u : Sigma J) (sigma : ℤ→Sigma J→Sigma J)
    (hm : D.StrictPeriodMarked33 sigma u) (ext : Universal k K) :
    ∃ L : Subfield k, Countable L ∧
      ∃ (D₀ : Packet L I B e J) (ι : L →+* K),
        D₀.change L.subtype = D ∧ D₀.Valid ∧ (D₀.change ι).Valid ∧
          D₀.StrictPeriodMarked33 sigma u ∧ (D₀.change ι).StrictPeriodMarked33 sigma u := by
  obtain ⟨L,hL,D₀,ι,ha,hv,hv'⟩ := D.transport h ext
  have h₀ : D₀.StrictPeriodMarked33 sigma u :=
    (strictPeriodMarked_change_iff33 D₀ sigma u L.subtype).mp (ha.symm ▸ hm)
  exact ⟨L,hL,D₀,ι,ha,hv,hv',h₀,(strictPeriodMarked_change_iff33 D₀ sigma u ι).mpr h₀⟩

end Packet
#print axioms unital_change_iff33
#print axioms Packet.transport_strictPeriodMarked33
end HigherReconstruction.ContactDescent.Small
