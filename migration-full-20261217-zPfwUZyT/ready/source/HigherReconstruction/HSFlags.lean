import HigherReconstruction.HRThree
import HigherReconstruction.PeifferNodeSingular

/-!
# Prime flags of small length and the actual local regularity test
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open ResidueDual.Node.Sing
open scoped Classical
universe u
variable {S R : Type u} [CommRing S] [CommRing R] {p I : Ideal S}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800



namespace Flags

theorem one (hp : p.IsPrime) (h : One I p) : Flag I p 1 := by
  obtain ⟨q,hq,iq,qp⟩ := h
  refine ⟨![q,p],?_,?_⟩
  · intro a b ab
    fin_cases a <;> fin_cases b <;> first | exact qp | exact absurd ab (by decide)
  · intro a
    fin_cases a
    · exact ⟨hq,iq,qp.le⟩
    · exact ⟨hp,iq.trans qp.le,le_rfl⟩

theorem two (hp : p.IsPrime) (h : Two I p) : Flag I p 2 := by
  obtain ⟨r,hr,rp,q,hq,iq,qr⟩ := h
  refine ⟨![q,r,p],?_,?_⟩
  · intro a b ab
    fin_cases a <;> fin_cases b <;>
      first | exact qr | exact rp | exact qr.trans rp | exact absurd ab (by decide)
  · intro a
    fin_cases a
    · exact ⟨hq,iq,(qr.trans rp).le⟩
    · exact ⟨hr,iq.trans qr.le,rp.le⟩
    · exact ⟨hp,iq.trans (qr.trans rp).le,le_rfl⟩

theorem of_one (h : Flag I p 1) : One I p := by
  obtain ⟨q,h,m⟩ := h
  exact ⟨_,(m 0).1,(m 0).2.1,(h (by decide : (0:Fin 2)<1)).trans_le (m 1).2.2⟩

theorem of_two (h : Flag I p 2) : Two I p := by
  obtain ⟨q,h,m⟩ := h
  exact ⟨_,(m 1).1,(h (by decide : (1:Fin 3)<2)).trans_le (m 2).2.2,
    _,(m 0).1,(m 0).2.1,h (by decide : (0:Fin 3)<1)⟩

theorem of_three {d : ℕ} (h : Flag I p d) (hd : 3 ≤ d) : Three I p := by
  obtain ⟨q,h,m⟩ := h
  let i : Fin (d+1) := ⟨0,by omega⟩
  let j : Fin (d+1) := ⟨1,by omega⟩
  let k : Fin (d+1) := ⟨2,by omega⟩
  let l : Fin (d+1) := ⟨3,by omega⟩
  exact ⟨_,(m k).1,(h (show k < l from Nat.lt_succ_self _)).trans_le (m l).2.2,
    _,(m j).1,h (show j < k from Nat.lt_succ_self _),
    _,(m i).1,(m i).2.1,h (show i < j from Nat.lt_succ_self _)⟩

theorem low (hp : p.IsPrime) (hi : I ≤ p) (h : LowRegular I p) (h₂ : ¬Two I p) :
    RegularAt I p := by
  by_cases h₁ : One I p
  · obtain ⟨a,ha,g⟩ := h.2 h₁
    refine ⟨1,one hp h₁,mt of_two h₂,fun _ => a,fun _ => ha,?_⟩
    intro x hx
    obtain ⟨s,hs,m⟩ := g x hx
    have ha' : a ∈ Ideal.span (Set.range fun _ : Fin 1 => a) := Ideal.subset_span ⟨0,rfl⟩
    have big : addOne I a ≤ I ⊔ Ideal.span (Set.range fun _ : Fin 1 => a) :=
      sup_le_sup le_rfl (by rwa [Ideal.span_singleton_le_iff_mem])
    exact ⟨s,hs,big m⟩
  · refine ⟨0,⟨fun _ => p,?_,fun _ => ⟨hp,hi,le_rfl⟩⟩,mt of_one h₁,
      Fin.elim0,fun i => Fin.elim0 i,?_⟩
    · intro i j hij
      omega
    · intro x hx
      obtain ⟨s,hs,m⟩ := h.1 h₁ x hx
      exact ⟨s,hs,Ideal.mem_sup_left m⟩

#print axioms low
#print axioms of_three
end Flags

end HigherReconstruction.D5Contact.Formal.Geometry.Height

