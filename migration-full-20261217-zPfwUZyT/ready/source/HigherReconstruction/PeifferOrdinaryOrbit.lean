import HigherReconstruction.PeifferOrdinaryIdentify
import HigherReconstruction.PeifferStepIso
import Mathlib.RingTheory.Jacobson.Ideal

/-! # Specialization to φ_ω and exactly the cyclic orbit of the manuscript -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

variable {a : Actions k C A M} {b : Actions k D B N} {φ : A ≃ₐ[k] B}
  (t : Change a b φ)

theorem centre_radical (ψ : A ≃ₐ[k] B) :
    Ideal.map (Subring.centerCongr ψ.toRingEquiv).toRingHom
      (Ideal.jacobson (⊥ : Ideal (Subring.center A))) =
    Ideal.jacobson (⊥ : Ideal (Subring.center B)) := by
  rw [Ideal.map_jacobson_of_bijective
    (f := (Subring.centerCongr ψ.toRingEquiv).toRingHom)
    (Subring.centerCongr ψ.toRingEquiv).bijective,Ideal.map_bot]

variable [SMulCommClass C k M] [SMulCommClass D k N]

theorem three_image (x : HH a 3) : three a '' cyclic C x = cyclic C (three a x) :=
  transport_cyclic (RingEquiv.refl C) (three a) (map_smul (three a)) x

theorem three_orbit (g : a.cycles) (h : b.cycles) :
    transportEquiv t 3 '' cyclic C (classOf a 3 (fromCycle a g)) =
        cyclic D (classOf b 3 (fromCycle b h)) ↔
      t.transportEquiv '' cyclic C (a.kappa g) = cyclic D (b.kappa h) := by
  rw [transport_cyclic t.centre _ (centre_action t 3),
      transport_cyclic t.centre _ t.transport_smul]
  have inj (x y : Set (HH b 3)) : three b '' x = three b '' y ↔ x = y :=
    (Set.image_injective.mpr (three b).injective).eq_iff
  rw [← inj,three_image,three_image,three_natural]
  rfl

#print axioms centre_radical
#print axioms three_orbit
end Ordinary
end HigherReconstruction.FixedPhi

namespace HigherReconstruction.ResidueDual.Parameter
open FixedPhi.Ordinary
universe u
variable {k A B R S : Type u} [Field k] [Ring A] [Ring B] [Ring R] [Ring S]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra k S]
  [Algebra (O k) R] [Algebra (O k) S]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [IsLocalRing (O k)]
  (F : Parameter k A R) (G : Parameter k B S) (φ : A ≃ₐ[k] B)

def phiStar (n : ℤ) : HH F.actions n ≃ HH G.actions n :=
  transportEquiv (F.intrinsic G φ).change n

theorem phiSharp (f : List A → Omega k R) (w : List B) (p : Principal k S) :
    Omega.unwrap (push (F.intrinsic G φ).change f w) p =
    Omega.unwrap (f (w.map φ.symm)) ((F.intrinsic G φ).loc.symm p) := rfl

theorem phiStar_orbit (x : F.actions.cycles) (y : G.actions.cycles) :
    F.phiStar G φ 3 '' FixedPhi.cyclic (Subring.center R)
        (classOf F.actions 3 (fromCycle F.actions x)) =
        FixedPhi.cyclic (Subring.center S) (classOf G.actions 3 (fromCycle G.actions y)) ↔
    (F.intrinsic G φ).change.transportEquiv '' FixedPhi.cyclic (Subring.center R)
        (F.actions.kappa x) = FixedPhi.cyclic (Subring.center S) (G.actions.kappa y) :=
  three_orbit _ _ _

#print axioms phiStar
#print axioms phiSharp
#print axioms phiStar_orbit
end HigherReconstruction.ResidueDual.Parameter

