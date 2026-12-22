import HigherReconstruction.PeifferBoothFullEvalWord31

/-! The strict extension on the same full derived quotient. Its two
generator equations determine this very map, not just its cohomology.
No quasi-isomorphism or relative quotient applicability is asserted. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined

open HHPrimitive.COS HHBarMap.DGSide
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (D : AlgebraDG k) (a : Λ →ₐ[k] D.T) (h : D.T)
  (eh : a W.e * h = h) (he : h * a W.e = h)
  (a0 : ∀ x, a x ∈ D.W 0) (ad : ∀ x, D.d (a x) = 0)
  (h1 : h ∈ D.W (-1)) (hd : D.d h = a W.e)

include a0 ad h1 hd in
theorem boothFullEval_all_d31 (x : W.Q) :
    D.d (W.eval a h eh he x) = W.eval a h eh he ((full W).d x) := by
  let dW : W.Q →ₗ[k] W.Q := (full W).d
  let g : W.Q →ₗ[k] D.T := (W.eval a h eh he).toLinearMap
  let post : W.Q →ₗ[k] D.T := D.d.comp g
  let pre : W.Q →ₗ[k] D.T := g.comp dW
  let z : W.Q →ₗ[k] D.T := post - pre
  have hz (y : W.Q) :
      z y = D.d (W.eval a h eh he y) - W.eval a h eh he ((full W).d y) := rfl
  have b : (⨆ n, W.piece n) ≤ LinearMap.ker z := by
    apply iSup_le
    intro n
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [hz]
    exact sub_eq_zero.mpr (boothFullEval_word_d31 W D a h eh he a0 ad h1 hd w)
  rw [W.piece_span] at b
  have bx : z x = 0 := LinearMap.mem_ker.mp (b Submodule.mem_top)
  rw [hz] at bx
  exact sub_eq_zero.mp bx

include a0 h1 in
theorem boothFullEval_grade31 {i : ℤ} {x : W.Q} (hx : x ∈ (full W).W i) :
    W.eval a h eh he x ∈ D.W i := by
  by_cases pos : 0 < i
  · rw [full_nonpositive W i pos,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  · change x ∈ W.signedPiece i at hx
    rw [W.signed_nonpos (by omega : i ≤ 0)] at hx
    let P : ℕ → Submodule k D.T := fun n => D.W (-(n:ℤ))
    have mulP {m n : ℕ} {x y : D.T} (bx : x ∈ P m) (by' : y ∈ P n) :
        x*y ∈ P (n+m) := by
      change x*y ∈ D.W (-((n+m : ℕ) : ℤ))
      have z : -((n+m : ℕ) : ℤ) = -(m:ℤ) + -(n:ℤ) := by omega
      rw [z]
      exact D.valid.product bx by'
    have r : W.eval a h eh he x ∈ P i.natAbs :=
      W.eval_homogeneous a h eh he P mulP a0 h1 hx
    have e : -(i.natAbs:ℤ) = i := by omega
    change W.eval a h eh he x ∈ D.W (-(i.natAbs:ℤ)) at r
    rwa [e] at r

#print axioms boothFullEval_all_d31
#print axioms boothFullEval_grade31
end HigherReconstruction.PeifferBar.Adjoined
