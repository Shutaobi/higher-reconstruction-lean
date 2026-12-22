import HigherReconstruction.UBLift
import HigherReconstruction.UBMorph

/-!
# Good truncation takes every quasi-isomorphism to a quasi-isomorphism

Positive acyclicity is not needed for that assertion. It is needed
only for an inclusion of a truncation into the original to be an
equivalence. This distinction avoids a hypothesis on the interiors
of the zigzag.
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
namespace Unbounded

variable {A : Space k V} {B : Space k W}

namespace Morphism
variable (f : Morphism A B)

theorem kills : A.drop ≤ LinearMap.ker (B.q.comp f.f) := by
  apply A.killed
  · exact fun _ h _ hx => B.q_positive h (f.graded hx)
  · intro x hx
    rw [LinearMap.comp_apply,f.comm]
    exact B.q_zero_boundary (f.graded hx)

def tau : Arrow A.tau B.tau where
  f := A.drop.liftQ _ f.kills
  graded := by rintro _ _ ⟨x,hx,rfl⟩;exact B.q_grade (f.graded hx)
  comm := by
    intro x
    obtain ⟨v,rfl⟩ := A.onto x
    exact congrArg B.q (f.comm v)

theorem natural (x : Dual k B.quotient) :
    A.incl.f (f.tau.pc.f x) = f.pc.f (B.incl.f x) := rfl

theorem preserves (h : QuasiIso f.pc) : QuasiIso f.tau.pc := by
  apply ConeExact.quasiIso
  intro n a b ha hb hda hdb
  rcases le_or_gt n 0 with hn|hn
  · have ca : B.pc.d (B.incl.f a) = 0 := by rw [← B.incl.comm,hda,map_zero]
    have cb : A.pc.d (A.incl.f b) = f.pc.f (B.incl.f a) := by
      rw [← A.incl.comm,hdb,f.natural]
    obtain ⟨u,v,hu,hv,he,hg⟩ := h.cone n _ _ (B.incl.graded ha) (A.incl.graded hb) ca cb
    have hz : n=0 → B.pc.d u=0 := by
      intro hn
      rw [← he,B.tau.pc_nonpos (n:=n+1) (by omega) ha,map_zero]
    obtain ⟨x,hx,rfl⟩ := B.factor hn hu hz
    obtain ⟨y,hy,rfl⟩ := A.factor (n:=n-1) (by omega) hv (by omega)
    refine ⟨x,y,hx,hy,B.injective ?_,A.injective ?_⟩
    · rw [B.incl.comm,he]
    · rw [map_add,f.natural,A.incl.comm,hg]
  · refine ⟨0,0,(B.tau.pc.C _).zero_mem,(A.tau.pc.C _).zero_mem,?_,?_⟩
    · rw [B.tau.pc_nonpos (n:=n+1) (by omega) ha,map_zero]
    · rw [A.tau.pc_nonpos hn hb,map_zero,map_zero,add_zero]

#print axioms preserves
end Morphism

namespace Space
variable (A)

theorem inclusion_good (nonpos : ∀ i, 0 < i → ∀ x ∈ A.pc.C i, x=0) :
    QuasiIso A.incl := by
  apply ConeExact.quasiIso
  intro n a b ha hb _ hdb
  rcases le_or_gt n 0 with hn|hn
  · have hz : n=0 → A.pc.d b=0 := by
      intro h
      rw [hdb,A.tau.pc_nonpos (n:=n+1) (by omega) ha,map_zero]
    obtain ⟨x,hx,rfl⟩ := A.factor hn hb hz
    refine ⟨x,0,hx,(A.pc.C _).zero_mem,A.injective ?_,?_⟩
    · rw [A.incl.comm,hdb]
    · rw [map_zero,add_zero]
  · refine ⟨0,0,(A.tau.pc.C _).zero_mem,(A.pc.C _).zero_mem,?_,?_⟩
    · rw [A.tau.pc_nonpos (n:=n+1) (by omega) ha,map_zero]
    · rw [nonpos n hn b hb,map_zero,map_zero,add_zero]

#print axioms inclusion_good
end Space
end Unbounded
end HigherReconstruction.PCDual
