import HigherReconstruction.HHPeriodThick
import HigherReconstruction.HHPeriodPowers

/-!
# §4.1: intrinsic boundedness and the kernel of extension of scalars

Here Q denotes the free rank-one perfect object. Testing with it computes
ordinary cohomology. The intrinsic criterion is proved without periodicity
or a chosen dg algebra, with a threshold depending on the test object.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

def Bounded (Y X : O) : Prop :=
  ∃ N : ℤ, ∀ i ≤ N, ∀ a ∈ C.W Y X i, a = 0

def Intrinsic (X : O) : Prop := ∀ Y, C.Bounded Y X

theorem bounded_range (X Y : O) :
    C.Bounded X Y ↔ Range false (fun i => ∀ a ∈ C.W X Y i, a = 0) :=
  Range.eventually.symm

theorem bounded_source (T : O) : C.Thick (fun Y => C.Bounded Y T) := by
  constructor
  · intro A B s j r _ gr e h
    apply (C.bounded_range _ _).mpr
    refine Range.translate ((C.bounded_range _ _).mp h) (-s) ?_
    intro i hi f hf
    have z := hi _ (C.mul_mem' gr hf (by omega))
    rw [← C.one_mul f,← e,C.assoc,z,C.mul_zero]
  · intro A B J a b c t hA hB
    apply (C.bounded_range _ _).mpr
    refine Range.consecutive ((C.bounded_range _ _).mp hA)
      ((C.bounded_range _ _).mp hB) (-1) ?_
    intro i _ h₁ h₂ _ f hf
    have z := h₁ _ (C.mul_mem' t.gb hf (by omega))
    obtain ⟨g,hg⟩ := (t.ctr₂ T i ⟨f,hf⟩).mp (Subtype.ext z)
    have e := congrArg Subtype.val hg
    change C.mul c g.val = f at e
    exact e.symm.trans (by rw [h₂ _ g.property,C.mul_zero])

theorem bounded_target (T : O) : C.Thick (C.Bounded T) := by
  constructor
  · intro A B s j r gj _ e h
    apply (C.bounded_range _ _).mpr
    refine Range.translate ((C.bounded_range _ _).mp h) s ?_
    intro i hi f hf
    have z := hi _ (C.mul_mem hf gj)
    rw [← C.mul_one f,← e,← C.assoc,z,C.zero_mul]
  · intro A B J a b c t hA hB
    apply (C.bounded_range _ _).mpr
    refine Range.consecutive ((C.bounded_range _ _).mp hA)
      ((C.bounded_range _ _).mp hB) 1 ?_
    intro i _ h₁ h₂ _ f hf
    have z := h₂ _ (C.mul_mem hf t.gc)
    obtain ⟨g,hg⟩ := (t.cov₂ T i ⟨f,hf⟩).mp (Subtype.ext z)
    have e := congrArg Subtype.val hg
    change C.mul g.val b = f at e
    exact e.symm.trans (by rw [h₁ _ g.property,C.zero_mul])

theorem bounded_iff {Q : O} (gen : C.Generator Q) (X : O) :
    C.Bounded Q X ↔ C.Intrinsic X :=
  ⟨fun h => gen _ (C.bounded_source X) h,fun h => h Q⟩

theorem periodic_vanish {Q : O} (gen : C.Generator Q)
    {s : ℤ} (hs : s < 0) (u : C.Iso Q Q s) (h : C.Bounded Q X) : C.IsZero X := by
  obtain ⟨N,t⟩ := h
  apply gen.detects
  intro i a ha
  obtain ⟨m,_,hm⟩ := arbitrarily_negative hs (N-i)
  exact (u.pow m).cancel_zero
    (t _ (by omega : (m:ℤ)*s+i ≤ N) _ (C.mul_mem (u.pow m).grade ha))

end Cat

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

structure Tail (Q : O) : Prop where
  source : C.Generator Q
  target : D.Generator (f Q)
  negative : ∃ N : ℤ, ∀ i ≤ N, Function.Bijective (F.atDeg Q Q i)
  period : ∃ s : ℤ, s < 0 ∧ Nonempty (D.Iso (f Q) (f Q) s)

namespace Tail
variable {F} {Q : O} (h : F.Tail Q)
include h

theorem pairs (X Y : O) :
    ∃ N : ℤ, ∀ i ≤ N, Function.Bijective (F.atDeg X Y i) :=
  F.eventual_pairs h.source h.negative X Y

theorem bounded (X Y : O) : C.Bounded X Y ↔ D.Bounded (f X) (f Y) := by
  obtain ⟨N,t⟩ := h.pairs X Y
  constructor
  · rintro ⟨M,r⟩
    refine ⟨min M N, ?_⟩
    intro i hi a ha
    obtain ⟨b,hb,rfl⟩ := F.full_at (t i (by omega)).surjective ha
    rw [r i (by omega) b hb,map_zero]
  · rintro ⟨M,r⟩
    refine ⟨min M N, ?_⟩
    intro i hi a ha
    exact F.faithful_at (t i (by omega)).injective ha (r i (by omega) _ (F.grade ha))

theorem kernel (X : O) : C.Bounded Q X ↔ D.IsZero (f X) := by
  rw [h.bounded Q X]
  obtain ⟨s,hs,⟨u⟩⟩ := h.period
  exact ⟨D.periodic_vanish h.target hs u,
    fun e => ⟨0,fun _ _ a _ => D.to_zero e a⟩⟩

theorem intrinsic_kernel (X : O) : C.Intrinsic X ↔ D.IsZero (f X) :=
  (C.bounded_iff h.source X).symm.trans (h.kernel X)

end Tail
end Cat.Functor

end HigherReconstruction.Periodic
