import HigherReconstruction.PeifferOrbitLocal
import HigherReconstruction.PeifferOrdinaryOrbit
/-! # Literal coefficient pullback and ordinary HH in every integer degree -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
universe u
variable {k R S T : Type u} [Field k] [Ring R] [Ring S] [Ring T]
    [Algebra (O k) R] [Algebra (O k) S] [Algebra (O k) T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [IsScalarTower k (O k) T]
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 125000

variable {A B C : Type u} [Ring A] [Ring B] [Ring C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    (F : Parameter k A R) (G : Parameter k B S) (H : Parameter k C T)
    (φ : A ≃ₐ[k] B) (ψ : B ≃ₐ[k] C)

open FixedPhi.Ordinary
variable [IsLocalRing (O k)]

theorem phiSharp_trans (f : List A → Omega k R) :
    push (F.intrinsic H (φ.trans ψ)).change f =
      push (G.intrinsic H ψ).change (push (F.intrinsic G φ).change f) := by
  funext w
  rw [push_apply,push_apply,push_apply,List.map_map]
  exact F.intrinsic_dual_trans G H φ ψ (f (w.map (φ.trans ψ).symm))

theorem phiSharp_id (f : List A → Omega k R) :
    push (F.intrinsic F AlgEquiv.refl).change f = f := by
  funext w
  have wh : w.map (AlgEquiv.refl : A ≃ₐ[k] A).symm = w := by
    simp
  rw [push_apply,wh]
  exact F.intrinsic_dual_id (f w)

theorem phiStar_trans (n : ℤ) (x : HH F.actions n) :
    F.phiStar H (φ.trans ψ) n x = G.phiStar H ψ n (F.phiStar G φ n x) := by
  obtain ⟨g,rfl⟩ := Submodule.mkQ_surjective (bounds F.actions n) x
  exact congrArg (classOf H.actions n)
    (show pushCycle (F.intrinsic H (φ.trans ψ)).change n g =
      pushCycle (G.intrinsic H ψ).change n (pushCycle (F.intrinsic G φ).change n g) from
        Subtype.ext (F.phiSharp_trans G H φ ψ g.val))

theorem phiStar_id (n : ℤ) (x : HH F.actions n) :
    F.phiStar F AlgEquiv.refl n x = x := by
  obtain ⟨g,rfl⟩ := Submodule.mkQ_surjective (bounds F.actions n) x
  exact congrArg (classOf F.actions n)
    (show pushCycle (F.intrinsic F AlgEquiv.refl).change n g = g from
      Subtype.ext (F.phiSharp_id g.val))

theorem phiStar_image (n : ℤ) (X : Set (HH F.actions n)) :
    G.phiStar H ψ n '' (F.phiStar G φ n '' X) = F.phiStar H (φ.trans ψ) n '' X := by
  rw [Set.image_image]
  exact Set.image_congr fun x _ => (phiStar_trans F G H φ ψ n x).symm

#print axioms phiStar_trans
#print axioms phiStar_id
#print axioms phiStar_image

end HigherReconstruction.ResidueDual.Parameter

