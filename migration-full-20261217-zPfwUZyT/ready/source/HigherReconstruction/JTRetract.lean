import HigherReconstruction.JTAdic

/-!
# Every R-linear retract carries the corresponding restricted test chart
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
variable {R : Type u} [CommRing R] [Algebra k R] {I : Ideal R}
  {A B : Type u} [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A]
  [AddCommGroup B] [Module k B] [Module R B] [IsScalarTower k R B]


namespace Split
variable {G : Discrete k V} (P : Idem G) (E : A ≃ₗ[k] Dual k V)
    (i : B →ₗ[R] A) (p : A →ₗ[R] B)
    (hi : ∀ b, p (i b)=b)
    (hp : ∀ a, P.toArrow.pc.f (E a) = E (i (p a)))

def restricted : B →ₗ[k] Dual k P.R :=
  P.into.pc.f.comp (E.toLinearMap.comp (i.restrictScalars k))

theorem on_tests (b : B) (t : P.R) : restricted P E i b t = E (i b) t.val := rfl

include hi hp
theorem recover (b : B) : P.onto.pc.f (restricted P E i b) = E (i b) := by
  change P.toArrow.pc.f (E (i b)) = _
  rw [hp,hi]

theorem iso : Function.Bijective (restricted P E i) := by
  constructor
  · intro a b h
    have e := congrArg (P.onto.pc.f) h
    rw [recover P E i p hi hp,recover P E i p hi hp] at e
    exact (show Function.LeftInverse p i from hi).injective (E.injective e)
  · intro l
    obtain ⟨a,ha⟩ := E.surjective (P.onto.pc.f l)
    refine ⟨p a,?_⟩
    change P.into.pc.f (E (i (p a))) = l
    rw [← hp,ha]
    have e : P.toArrow.pc.f (P.onto.pc.f l) = P.onto.pc.f l :=
      (P.fixed_iff _).mpr ⟨l,rfl⟩
    rw [e,P.dual_retract]

theorem tests (h : Tests (moduleMk k R A I) E.toLinearMap) :
    Tests (moduleMk k R B I) (restricted P E i) where
  onto := moduleMk_surj k R B I
  lower n m hnm _ _ e := congrArg (moduleDown k R B I hnm) e
  dense := by
    intro l _
    obtain ⟨b,hb⟩ := (iso P E i p hi hp).surjective l
    exact ⟨b,fun t _ => LinearMap.congr_fun hb t⟩
  read := by
    intro t
    obtain ⟨n,hn⟩ := h.read t.val
    exact ⟨n,fun _ _ he => hn _ _ (quotient_congr k I n i he)⟩
  see := by
    intro n
    obtain ⟨s,hs⟩ := h.see n
    refine ⟨s.image P.onto.f,?_⟩
    intro a b he
    have h' : moduleMk k R A I n (i a) = moduleMk k R A I n (i b) := by
      apply hs
      intro v hv
      change E (i a) v = E (i b) v
      rw [← recover P E i p hi hp,← recover P E i p hi hp]
      exact he _ (Finset.mem_image_of_mem P.onto.f hv)
    simpa only [hi] using quotient_congr k I n p h'

#print axioms recover
#print axioms iso
#print axioms tests
end Split
end Joint
end HigherReconstruction.PCDual
