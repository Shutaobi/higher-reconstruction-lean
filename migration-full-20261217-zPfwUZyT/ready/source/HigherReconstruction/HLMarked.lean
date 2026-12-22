import HigherReconstruction.HLWord
import HigherReconstruction.HLConjugate

/-!
# Choose one odd inverse pair with all conjugations simultaneous up to homotopy
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000

variable {f : S}

variable {N : Type u} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]



variable {ι : Type}

namespace MF
/-- The odd cycle b is the desired unit and a is its inverse:
b zᵢ a − zₛᵢ is the actual differential of an odd matrix. -/
def Marked (F : MF S f m n) [Algebra K S] (z : ι → F.ZE K) (σ : Equiv.Perm ι)
    (j : F.Shift K) : Prop := ∀ i,
  ∃ r : U S m n, F.d r = (F.zUU j.b (F.zEU (z i) j.a)).val - (z (σ i)).val
#print axioms Marked
end MF

namespace Frame
variable (U : Frame F M) [Algebra K S]

theorem marked_pair (c : StablePair R M U.syz) (z : ι → F.ZE K) (σ : Equiv.Perm ι)
    (d : ∀ i, ViaFree (c.b.comp ((U.opposite.act (F.switchEven (z i))).comp c.a) -
      U.act (z (σ i)))) :
    ∃ j, F.Marked z σ j := by
  obtain ⟨x,hx⟩ := U.liftOdd U.opposite K c.a
  obtain ⟨y,hy⟩ := U.opposite.liftOdd U K c.b
  have h₁ := U.oneSide U.opposite c.a c.b c.ba x y hx hy
  have h₂ := F.shifted_boundary x (F.turn.switchOdd y) (U.opposite.oneSide U c.b c.a c.ab y x hy hx)
  exact ⟨⟨x,F.turn.switchOdd y,h₂,h₁⟩,fun i => U.word_bound U.opposite c x y hx hy _ _ (d i)⟩

variable {L P : Type u} [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [Module.Free R P] [Module.Finite R P]

theorem marked_cover (s : Slice R L P M) (c : StablePair R M L)
    (z : ι → F.ZE K) (σ : Equiv.Perm ι)
    (p : ∀ i, StablePair.Intertwines s c (U.act (z i)) (U.act (z (σ i)))) :
    ∃ j, F.Marked z σ j := by
  obtain ⟨d,hd⟩ := StablePair.compare s U.cover
  exact U.marked_pair (c.trans d) z σ
    (fun i => StablePair.conjugate hd (p i) (U.induces (z i)))

#print axioms marked_pair
#print axioms marked_cover
end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

