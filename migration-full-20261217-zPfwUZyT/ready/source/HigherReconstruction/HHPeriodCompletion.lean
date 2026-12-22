import HigherReconstruction.HHPeriodImage

/-!
# §4.1: extension to the idempotent completion

The generic completion consists of a fully faithful embedding into an
idempotent-complete triangulated category, where every object is a
summand of an embedded object. We need only the existence part of the
universal property. The extension is allowed to agree merely up to
natural isomorphism. Its full faithfulness and essential surjectivity are
conclusions, not parts of this data.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}
variable {I : Type z} {K : Cat.{u} I} {j : O → I} {ι : Functor V K j}
  {g : I → U} {H : Functor K D g}

structure Completion (ι : Functor V K j) : Prop where
  ff : ι.FullyFaithful
  complete : K.Complete
  shifts : K.Shifts
  cones : K.Cones
  summands : ∀ A : I, ∃ (X : O) (i : K.Hom A (j X)) (p : K.Hom (j X) A),
    i ∈ K.W A (j X) 0 ∧ p ∈ K.W (j X) A 0 ∧ K.mul i p = K.one A

structure Extends (ι : Functor V K j) (G : Functor V D f) (H : Functor K D g) where
  iso (X : O) : D.Iso (g (j X)) (f X) 0
  natural {X Y : O} (a : V.Hom X Y) :
    D.mul (H.map (ι.map a)) (iso Y).hom = D.mul (iso X).hom (G.map a)

/-- The extension part of the universal property of idempotent completion. -/
def Extension (ι : Functor V K j) (D : Cat.{u} U) : Prop :=
  D.Complete → ∀ {f : O → U} (G : Functor V D f),
    ∃ (g : I → U) (H : Functor K D g), Nonempty (Extends ι G H)

theorem Completion.generator (k : Completion ι) (q : Functor C V id)
    (gen : C.Generator Q) : K.Generator (j Q) := by
  intro P t h A
  obtain ⟨X,i,p,hi,hp,e⟩ := k.summands A
  have hX : P (j X) := gen _ (q.preimage (ι.preimage t)) h X
  exact t.split hi (by rw [show -(0:ℤ)=0 by omega];exact hp) e hX

namespace Extends
variable (e : Extends ι G H)
include e

theorem on_embedded (k : Completion ι) (ff : G.FullyFaithful) (X Y : O) (i : ℤ) :
    Function.Bijective (H.atDeg (j X) (j Y) i) := by
  constructor
  · apply (inj_iff _).mpr
    intro a ha
    obtain ⟨b,hb,eb⟩ := ι.full_at (k.ff X Y i).surjective a.property
    have z : H.map a.val = 0 := congrArg Subtype.val ha
    have gb : G.map b = 0 := (e.iso X).cancel_zero (by
      rw [← e.natural,eb,z,D.zero_mul])
    have bz := G.faithful_at (ff X Y i).injective hb gb
    apply Subtype.ext
    exact eb.symm.trans (by rw [bz,map_zero];rfl)
  · intro a
    have t := D.mul_mem' (D.mul_mem (e.iso X).cog a.property) (e.iso Y).grade
      (show -(0:ℤ)+i+0=i by omega)
    obtain ⟨b,hb,eb⟩ := G.full_at (ff X Y i).surjective t
    refine ⟨⟨ι.map b,ι.grade hb⟩,Subtype.ext ?_⟩
    change H.map (ι.map b) = a.val
    have h := e.natural b
    rw [eb,← D.assoc,← D.assoc,(e.iso X).left,D.one_mul] at h
    have w := congrArg (fun z => D.mul z (e.iso Y).inv) h
    simpa only [D.assoc,(e.iso Y).left,D.mul_one] using w

theorem dense (gen : D.Generator (f Q)) : Functor.Dense D g := by
  intro P t h
  have p : P (f Q) := t.split (e.iso Q).symm.grade (e.iso Q).symm.cog
    (e.iso Q).symm.left (h (j Q))
  exact gen P t p

theorem equivalence (k : Completion ι) (q : Functor C V id)
    (gen : C.Generator Q) (target : D.Generator (f Q))
    (ff : G.FullyFaithful) (fill : D.Fill) :
    H.FullyFaithful ∧ ∀ Y, Functor.InImage D g Y := by
  have z : H.Comparison true (j Q) (j Q) :=
    Range.everywhere.mpr (e.on_embedded k ff Q Q)
  have h : H.FullyFaithful := fun X Y => Range.everywhere.mp
    (H.all_pairs (k.generator q gen) z X Y)
  exact ⟨h,h.essentially_surjective k.complete k.shifts k.cones fill (e.dense target)⟩

end Extends
end Cat

end HigherReconstruction.Periodic
