import HigherReconstruction.DiagonalWalkRecursion

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
open DiagonalWeights

set_option maxHeartbeats 560000

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y z d t : S} {p q n r : ℤ}

theorem collapse_second_linear (f : TermsAt L r) (hf : Multilinear f)
    (v : Walk L y z) (a : (Table.hom L d y).X p) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    ∃ e : (Table.hom L t d).X q →ₗ[k] (Table.hom L x z).X n,
      ∀ b, collapse f v a b u h = e b := by
  have e₀ : v.deg+((p+q)-1+u.deg)+r=n := by omega
  obtain ⟨e, he⟩ := hf (p:=p+q) v u e₀
  let M : (Table.hom L t d).X q →ₗ[k] (Table.hom L t y).X (p+q) :=
    L.m rfl a
  let J := e.comp M
  by_cases hs : (v.deg+r+(p-1)) % 2 = 0
  · refine ⟨J, fun b => ?_⟩
    change twist (v.deg+r+(p-1)) (Slot f v u e₀ (M b)) = e (M b)
    rw [twist,if_pos hs,he]
  · refine ⟨-J, fun b => ?_⟩
    change twist (v.deg+r+(p-1)) (Slot f v u e₀ (M b)) = -e (M b)
    rw [twist,if_neg hs,he]

#print axioms collapse_second_linear
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Marked
end
