import HigherReconstruction.PeifferOrbitCochains
/-!
# Markings in the last corollary, d5:first-postnikov, TeX 4294–4302

Only the isomorphism α'⁻¹ βα is used. The orbit equality is on the
actual sets in normalized HH³; the target is the literal transport
equality of FixedPhi for that selected composite.
-/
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

def canonicalCyclic (x : F.actions.cycles) : Set (HH F.actions 3) :=
  FixedPhi.cyclic (Subring.center R) (classOf F.actions 3 (fromCycle F.actions x))

theorem phiStar_rename (α γ : A ≃ₐ[k] C) (n : ℤ) (X : Set (HH F.actions n)) :
    H.phiStar H (α.symm.trans γ) n '' (F.phiStar H α n '' X) =
      F.phiStar H γ n '' X := by
  have h : α.trans (α.symm.trans γ) = γ := by ext x; simp
  rw [F.phiStar_image H H,h]

theorem phiStar_marked (α : A ≃ₐ[k] C) (α' : B ≃ₐ[k] C) (β : C ≃ₐ[k] C)
    (n : ℤ) (X : Set (HH F.actions n)) (Y : Set (HH G.actions n)) :
    H.phiStar H β n '' (F.phiStar H α n '' X) =
      G.phiStar H α' n '' Y ↔
      F.phiStar G ((α.trans β).trans α'.symm) n '' X = Y := by
  have inj (U V : Set (HH G.actions n)) :
      G.phiStar H α' n '' U = G.phiStar H α' n '' V ↔ U = V :=
    (Set.image_injective.mpr (G.phiStar H α' n).injective).eq_iff
  have h : ((α.trans β).trans α'.symm).trans α' = α.trans β := by
    ext x
    simp
  rw [← inj,F.phiStar_image H H,F.phiStar_image G H,h]

theorem marked_orbit (α : A ≃ₐ[k] C) (α' : B ≃ₐ[k] C) (β : C ≃ₐ[k] C)
    (x : F.actions.cycles) (y : G.actions.cycles) :
    H.phiStar H β 3 '' (F.phiStar H α 3 '' F.canonicalCyclic x) =
      G.phiStar H α' 3 '' G.canonicalCyclic y ↔
      (F.intrinsic G ((α.trans β).trans α'.symm)).change.transportEquiv ''
          FixedPhi.cyclic (Subring.center R) (F.actions.kappa x) =
        FixedPhi.cyclic (Subring.center S) (G.actions.kappa y) :=
  (F.phiStar_marked G H α α' β 3 (F.canonicalCyclic x) (G.canonicalCyclic y)).trans
    (F.phiStar_orbit G _ x y)

#print axioms phiStar_rename
#print axioms phiStar_marked
#print axioms marked_orbit

end HigherReconstruction.ResidueDual.Parameter

