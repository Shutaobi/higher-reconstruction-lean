import HigherReconstruction.FBResult

/-!
# A universal free-syzygy bound and actual regular-element cuts
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


/-- Projective-dimension bound phrased using all finite free covers. -/
def Bound (S : Type u) [CommRing S] :
    ℕ → (M : Type u) → [AddCommGroup M] → [Module S M] → Prop
  | 0, M, _, _ => Module.Free S M
  | n+1, M, _, _ => ∀ (N F : Type u) [AddCommGroup N] [Module S N] [Module.Finite S N]
      [AddCommGroup F] [Module S F] [Module.Finite S F] [Module.Free S F],
      Slice S N F M → Bound S n N

def cover (p : F →ₗ[S] M) (hp : Function.Surjective p) : Slice S (LinearMap.ker p) F M where
  i := (LinearMap.ker p).subtype
  p := p
  inj := Subtype.val_injective
  onto := hp
  exactness := fun _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩

theorem bound_step {n : ℕ} (b : Bound S (n+1) M)
    [Module.Finite S N] [Module.Finite S F] [Module.Free S F]
    (e : Slice S N F M) : Bound S n N := by
  rw [Bound] at b
  exact b _ _ e

/-- The quotient X may be any representative of M/xM. -/
structure Cut (x : S) (M X : Type u) [AddCommGroup M] [Module S M]
    [AddCommGroup X] [Module S X] extends Slice S M M X where
  mul : ∀ m, i m = x • m

namespace Cut
variable {x : S} (t : Cut x M X)

include t in
theorem regular : Function.Injective (fun y : M => x • y) := by
  intro a b h
  apply t.inj
  rw [t.mul,t.mul]
  exact h

theorem exact_cut (z : M) : t.p z = 0 ↔ ∃ y, x • y = z := by
  simp only [t.exactness,t.mul]

def standard (x : S) (r : Function.Injective (fun y : M => x • y)) :
    Cut x M (M ⧸ LinearMap.range (LinearMap.lsmul S M x)) where
  i := LinearMap.lsmul S M x
  p := (LinearMap.range (LinearMap.lsmul S M x)).mkQ
  inj := r
  onto := Submodule.mkQ_surjective _
  exactness := fun _ => Submodule.Quotient.mk_eq_zero _
  mul := fun _ => rfl

variable (e : Slice S N F M)

def coverOver := cover (t.p.comp e.p) (t.onto.comp e.onto)

theorem lift_over (y : LinearMap.ker (t.p.comp e.p)) :
    ∃ (n : N) (z : F), e.i n + x • z = y.val := by
  obtain ⟨m,hm⟩ := (t.exact_cut (e.p y.val)).mp y.property
  obtain ⟨z,rfl⟩ := e.onto m
  obtain ⟨n,hn⟩ := (e.exactness (y.val - x • z)).mp
    (by rw [map_sub,map_smul,hm,sub_self])
  exact ⟨n,z,by rw [hn,sub_add_cancel]⟩

include t in
theorem relation (n : N) (z : F) (h : e.i n + x • z = 0) :
    ∃ u : N, n = x • u ∧ z = -e.i u := by
  have hz : e.p (-z) = 0 := by
    apply t.regular
    change x • e.p (-z) = x • (0 : M)
    rw [←map_smul,smul_neg,←eq_neg_of_add_eq_zero_left h,e.zero,smul_zero]
  obtain ⟨u,hu⟩ := (e.exactness _).mp hz
  refine ⟨u,e.inj ?_,by rw [hu,neg_neg]⟩
  rw [map_smul,hu,smul_neg]
  exact eq_neg_of_add_eq_zero_left h

#print axioms bound_step
#print axioms standard
#print axioms lift_over
#print axioms relation
end Cut
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

