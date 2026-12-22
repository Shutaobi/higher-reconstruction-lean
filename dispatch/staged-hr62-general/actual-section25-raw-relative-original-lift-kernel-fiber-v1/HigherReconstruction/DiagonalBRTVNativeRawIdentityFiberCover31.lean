import HigherReconstruction.DiagonalAcyclic

/-! The original native identity fiber projects onto the unsigned
tail. If the underlying raw cochain is acyclic, this projection
is a Cover; its second coordinate reads the exact signed homotopy. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
open DiagonalEnriched (Acyclic)

universe u v
variable {R : Type u} [CommRing R] {P D : Cochain.{u,v} R}

def nativeRawTailChain31 (g : Chain P D) :
    Chain (DiagonalTower.tail P) (DiagonalTower.tail D) where
  app n := g.app (n + 1)
  comm n x := g.comm (n + 1) x

def nativeRawIdentityFiberProjection31 (D : Cochain.{u,v} R) :
    Chain (fiber (Chain.id D)) (DiagonalTower.tail D) where
  app n := LinearMap.fst R (D.X (n + 1)) (D.X n)
  comm n x := rfl

theorem nativeRawIdentityFiberProjection_cover31 (D : Cochain.{u,v} R) (hD : Acyclic D) :
    Cover (nativeRawIdentityFiberProjection31 D) := by
  constructor
  · intro n x
    exact ⟨(x,0),rfl⟩
  · intro n z hz hz₀
    have h₁ : z.1 = 0 := hz₀
    have h₂ : z.1 - D.d (n + 1) z.2 = 0 :=
      congrArg (fun a : D.X (n + 1 + 1 + 1) × D.X (n + 1 + 1) => a.2) hz
    have hd : D.d (n + 1) z.2 = 0 := by
      rw [h₁,zero_sub] at h₂
      exact neg_eq_zero.mp h₂
    obtain ⟨v,hv⟩ := hD n z.2 hd
    refine ⟨(0,-v),Prod.ext ?_ ?_,rfl⟩
    · change D.d (n + 1) 0 = z.1
      exact (map_zero _).trans h₁.symm
    · change 0 - D.d n (-v) = z.2
      rw [map_neg,hv,zero_sub,neg_neg]

theorem nativeRawIdentityFiber_readNullRows31 (g : Chain P D)
    (e : Chain (DiagonalTower.tail P) (fiber (Chain.id D)))
    (h : Chain.comp (nativeRawIdentityFiberProjection31 D) e = nativeRawTailChain31 g) :
    ∃ H : ∀ n : ℤ, P.X (n + 1) →ₗ[R] D.X n,
      ∀ (n : ℤ) (x : P.X (n + 1)),
        g.app (n + 1) x = D.d n (H n x) + H (n + 1) (P.d (n + 1) x) := by
  let H (n : ℤ) : P.X (n + 1) →ₗ[R] D.X n :=
    (LinearMap.snd R (D.X (n + 1)) (D.X n)).comp (e.app n)
  refine ⟨H,?_⟩
  intro n x
  have hfst : (e.app n x).1 = g.app (n + 1) x :=
    congrArg (fun q : Chain (DiagonalTower.tail P) (DiagonalTower.tail D) =>
      q.app n x) h
  have h₂ : (e.app n x).1 - D.d n (H n x) = H (n + 1) (P.d (n + 1) x) :=
    congrArg (fun a : D.X (n + 1 + 1) × D.X (n + 1) => a.2) (e.comm n x)
  rw [hfst] at h₂
  calc
    _ = (g.app (n + 1) x - D.d n (H n x)) + D.d n (H n x) :=
      (sub_add_cancel _ _).symm
    _ = H (n + 1) (P.d (n + 1) x) + D.d n (H n x) :=
      congrArg (fun z : D.X (n + 1) => z + D.d n (H n x)) h₂
    _ = _ := add_comm _ _

#print axioms nativeRawIdentityFiberProjection_cover31
#print axioms nativeRawIdentityFiber_readNullRows31
end HigherReconstruction.DiagonalTower
end
