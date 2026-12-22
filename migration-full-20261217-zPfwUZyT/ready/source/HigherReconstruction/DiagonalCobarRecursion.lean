import HigherReconstruction.DiagonalCobarLinks

/-!
# Solving the unbounded product equations by a one-step invariant

At column i it suffices to remember bᵢ d yᵢ = bᵢ zᵢ. This allows
the next cycle to be lifted with the prescribed previous column.
There is no hidden finite-support hypothesis on the constructed y.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Cobar
variable (S : Cobar Q)

variable (P : ModuleR Q)

theorem solve (hp : ∀ X, Acyclic (P.c X))
    (z : ∀ i, (maps P (S.col i)).X (n+1))
    (h₀ : (maps P (S.col 0)).d (n+1) (z 0) = 0)
    (hs : ∀ i, (maps P (S.col (i+1))).d (n+1) (z (i+1)) + S.shift P i (n+1) (z i) = 0) :
    ∃ y : ∀ i, (maps P (S.col i)).X n,
      (maps P (S.col 0)).d n (y 0) = z 0 ∧
      ∀ i, (maps P (S.col (i+1))).d n (y (i+1)) + S.shift P i n (y i) = z (i+1) := by
  let W := fun i => {x : (maps P (S.col i)).X n //
    S.shift P i (n+1) ((maps P (S.col i)).d n x) = S.shift P i (n+1) (z i)}
  obtain ⟨a,ha⟩ := (S.cell 0).good P hp n (z 0) h₀
  let first : W 0 := ⟨a,congrArg (S.shift P 0 (n+1)) ha⟩
  have next : ∀ i (x : W i), ∃ y : W (i+1),
      (maps P (S.col (i+1))).d n y.val + S.shift P i n x.val = z (i+1) := by
    intro i x
    have hc : (maps P (S.col (i+1))).d (n+1) (z (i+1) - S.shift P i n x.val) = 0 := by
      rw [map_sub,S.shift_d,x.property,sub_neg_eq_add,hs]
    obtain ⟨y,hy⟩ := (S.cell (i+1)).good P hp n _ hc
    refine ⟨⟨y,?_⟩,(eq_sub_iff_add_eq.mp hy)⟩
    rw [hy,map_sub,S.shift_sq,sub_zero]
  choose f hf using next
  let seq : ∀ i, W i := fun i => Nat.rec (motive:=W) first f i
  exact ⟨fun i => (seq i).val,ha,fun i => hf i (seq i)⟩

#print axioms solve
end Cobar
end
end HigherReconstruction.DiagonalEnriched
