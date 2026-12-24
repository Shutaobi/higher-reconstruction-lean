import HigherReconstruction.D5GeoKernelBar
import HigherReconstruction.HHPeriodProduct

/-! Compare the ACTUAL maps on h-words. Same raw coefficients, not just the
same induced H⁰, are required. The primitive is ττ′, in degree -2. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic BarCoderivation
open PeifferBar PeifferBar.Adjoined
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
variable {B : AlgebraDG k} (f g : StrictDG (full W).W (full W).d B.W B.d)
  (same : ∀ a : Λ, f.alg (W.i a) = g.alg (W.i a))
set_option maxRecDepth 6200
set_option maxHeartbeats 900000

include same in
/-- The two readings of every one-h tensor differ by an actual boundary, even
before choosing a balanced cycle. No equality on the free contraction is used. -/
theorem originalDifferentContractorsWordBoundary81 (v : W.words.U) :
    ∃ q ∈ B.W (-2), B.d q = g.alg (W.in1 v) - f.alg (W.in1 v) := by
  let t := f.alg W.hc
  let s := g.alg W.hc
  let E := f.alg (W.i W.e)
  have h₁ : W.hc ∈ (full W).W (-1) := W.h_mem
  have ht : t ∈ B.W (-1) := f.grade h₁
  have hs : s ∈ B.W (-1) := g.grade h₁
  have dt : B.d t = E := (f.chain W.hc).symm.trans (congrArg f.alg W.d_h)
  have ds : B.d s = E := ((g.chain W.hc).symm.trans (congrArg g.alg W.d_h)).trans (same W.e).symm
  have tE : t*E = t := (map_mul f.alg _ _).symm.trans (congrArg f.alg W.he)
  have Es : E*s = s := by
    change f.alg (W.i W.e) * g.alg W.hc = g.alg W.hc
    rw [same W.e]
    exact (map_mul g.alg _ _).symm.trans (congrArg g.alg W.eh)
  have sk : koszulSign k (-1) = -1 := if_neg (by decide)
  have s0 : koszulSign k 0 = 1 := if_pos (by decide)
  have hts : t*s ∈ B.W (-2) := B.valid.product ht hs
  have dts : B.d (t*s) = s-t := by
    rw [B.valid.leibniz ht, dt, ds, Es, tE, sk, neg_one_smul, sub_eq_add_neg]
  have gr (a : Λ) : f.alg (W.i a) ∈ B.W 0 :=
    f.grade (show W.i a ∈ (full W).W 0 from W.i_mem a)
  have cl (a : Λ) : B.d (f.alg (W.i a)) = 0 :=
    (f.chain _).symm.trans ((congrArg f.alg (W.d_i a)).trans (map_zero _))
  refine W.words.span1 (fun w : W.words.U =>
    ∃ q ∈ B.W (-2), B.d q = g.alg (W.in1 w) - f.alg (W.in1 w)) ?_ ?_ ?_ v
  · exact ⟨0,(B.W _).zero_mem,by simp⟩
  · intro a b _ _
    have kab : f.alg (W.i a) * (t*s) ∈ B.W (-2) := B.valid.product (gr a) hts
    refine ⟨(f.alg (W.i a) * (t*s)) * f.alg (W.i b), B.valid.product kab (gr b), ?_⟩
    calc
      _ = (f.alg (W.i a) * (s-t)) * f.alg (W.i b) := by
        rw [B.valid.leibniz kab, cl b, mul_zero, smul_zero, add_zero,
          B.valid.leibniz (gr a), cl a, zero_mul, zero_add, s0, one_smul, dts]
      _ = _ := by
        simp only [W.in1_word_assoc, map_mul, ← same a, ← same b, mul_sub, sub_mul]
        rfl
  · rintro x y ⟨u,hu,du⟩ ⟨v',hv,dv⟩
    refine ⟨u+v',(B.W _).add_mem hu hv,?_⟩
    simp only [map_add,du,dv]
    abel

include same in
/-- Thus the original balanced kernel, or any class in H⁻¹, has a
contraction-independent read on this same enhanced object. -/
theorem originalDifferentContractorsNegativeRead81 [Nontrivial W.words.fragment.H0] :
    g.onH (-1) = f.onH (-1) := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := (negative W).surjective x
  obtain ⟨v,rfl⟩ := representatives W u
  simp only [negative_mk]
  change cls B (-1) (g.cycles (-1) (word W v)) = cls B (-1) (f.cycles (-1) (word W v))
  exact (cls_eq _ _).mpr (originalDifferentContractorsWordBoundary81 W f g same v.val)

#print axioms originalDifferentContractorsWordBoundary81
#print axioms originalDifferentContractorsNegativeRead81
end HigherReconstruction.D5Contact.Formal.Geometry.BarRead
end
