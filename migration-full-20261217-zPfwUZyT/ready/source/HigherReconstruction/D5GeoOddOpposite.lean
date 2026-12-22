import HigherReconstruction.D5GeoOddClasses

/-!
View the other component of an odd cocycle as a map from a first
syzygy to the given module. This realizes the Ext convention with
the projective resolution in the first variable.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]

open Through

def swap {f : S} (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] :
    F.ZU K →ₗ[K] F.turn.ZU K where
  toFun := F.switchOdd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem swap_surj {f : S} (F : MF S f m n) (K : Type u) [Field K] [Algebra K S] :
    Function.Surjective (swap F K) := fun x => ⟨F.turn.switchOdd x,rfl⟩

theorem swap_boundary (z : F.ZU K) :
    (∃ a : MF.E S n m, F.turn.e a=(F.switchOdd z).val) ↔
    ∃ b : MF.E S m n, F.e b=z.val := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a.swap,congrArg Prod.swap ha⟩
  · rintro ⟨b,hb⟩
    exact ⟨b.swap,congrArg Prod.swap hb⟩

def turned (K : Type u) [Field K] [Algebra K S] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsScalarTower K S M] :
    Classes (F.chain K) (StableHom R N M) where
  q := (V.oddClasses U K).q.comp (swap F K)
  onto := (V.oddClasses U K).onto.comp (swap_surj F K)
  zero x := ((V.oddClasses U K).zero (F.switchOdd x)).trans (swap_boundary x)

variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

theorem turned_apply (x : F.ZU K) :
    (U.turned V K).q x=(nulls R N M).mkQ (V.oddAct U (F.switchOdd x)) := rfl

theorem turned_left (z : F.ZE K) (x : F.ZU K) :
    (U.turned V K).q (F.zEU z x) =
    (nulls R N M).mkQ ((U.act z).comp (V.oddAct U (F.switchOdd x))) :=
  V.odd_left U (rotate z) (F.switchOdd x)

theorem turned_right (x : F.ZU K) (z : F.ZE K) :
    (U.turned V K).q (F.zUE x z) =
    (nulls R N M).mkQ ((V.oddAct U (F.switchOdd x)).comp (V.act (rotate z))) :=
  V.odd_right U (F.switchOdd x) (rotate z)


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
