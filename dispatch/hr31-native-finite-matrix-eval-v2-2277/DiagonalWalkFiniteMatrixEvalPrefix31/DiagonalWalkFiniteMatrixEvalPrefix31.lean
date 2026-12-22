import HigherReconstruction.DiagonalWalkFiniteMatrixEval31
import HigherReconstruction.DiagonalWalkRawScanMultilinearLocal31

/-! The finite matrix evaluation is linear in a letter already present
in its native prefix, as seen by the actual prefix recursion. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z : S} {i j : Unit} {r p n : ℤ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
local notation "B" => (Table.single (matrixAlgebra31 L))

namespace Vary31
variable {V W I : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Fintype I]

theorem sum (f : I → V → W) (h : ∀ i, Vary31 k (f i)) : Vary31 k (fun a => ∑ i : I, f i a) := by
  classical
  let F : I → V →ₗ[k] W := fun i => (h i).choose
  refine ⟨∑ i : I, F i, fun a => ?_⟩
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (h i).choose_spec a)
end Vary31

theorem matrixEval31_prefix_eq (f : TermsAt L r) (w : Walk B i j)
    {u v : Walk L y z} {hu : u.deg+w.deg+r=n} {hv : v.deg+w.deg+r=n} (e : u=v) :
    matrixEval31 (x:=x) f u w hu = matrixEval31 (x:=x) f v w hv := by
  subst v
  rfl

theorem matrixEval31_vary_prefix {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (w : Walk B i j) :
    ∀ {d t : S} (u : Walk L t d) (h : (v.deg+(p-1+u.deg))+w.deg+r=n),
      Vary31 k (fun a : (L.hom d y).X p => matrixEval31 (x:=x) (n:=n) f (v.append (.cons a u)) w
        (by rw [deg_append,deg_cons]; exact h)) := by
  induction w with
  | nil j =>
      intro d t u h
      have e : v.deg+(p-1+u.deg)+r=n := by rw [deg_nil,add_zero] at h; exact h
      by_cases ht : x=t
      · subst t
        have hv : Vary31 k (fun a : (L.hom d y).X p => Slot f v u e a) := hf (p:=p) (n:=n) v u e
        refine hv.congr (fun a => ?_)
        have he : (v.append (.cons a u)).deg+0+r=n := by rw [deg_append,deg_cons,add_zero]; exact e
        change Slot f v u e a = matrixEval31 (x:=x) f (v.append (.cons a u)) (.nil j) he
        rw [matrixEval31_nil,dif_pos rfl]
        rfl
      · refine ⟨0,fun a=>?_⟩
        have he : (v.append (.cons a u)).deg+0+r=n := by rw [deg_append,deg_cons,add_zero]; exact e
        change matrixEval31 (x:=x) f (v.append (.cons a u)) (.nil j) he = 0
        rw [matrixEval31_nil,dif_neg ht]
  | cons b w ih =>
      rename_i q
      intro d t u h
      let u' (m : S) := u.append (.cons (b m t) (.nil m))
      have hu' (m : S) : (u' m).deg=u.deg+(q-1+0) := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
      have h' (m : S) : (v.deg+(p-1+(u' m).deg))+w.deg+r=n := by
        rw [hu']
        rw [deg_cons] at h
        omega
      let G (m : S) (a : (L.hom d y).X p) := matrixEval31 (x:=x) (n:=n) f (v.append (.cons a (u' m))) w
        (by rw [deg_append,deg_cons]; exact h' m)
      have hG (m : S) : Vary31 k (G m) := ih (u' m) (h' m)
      refine (Vary31.sum G hG).congr (fun a => ?_)
      have he : (v.append (.cons a u)).deg+(q-1+w.deg)+r=n := by
        rw [deg_append,deg_cons]
        exact h
      change (∑ m : S, G m a) = matrixEval31 (x:=x) f (v.append (.cons a u)) (.cons b w) he
      rw [matrixEval31_cons]
      apply Finset.sum_congr rfl
      intro m _
      exact matrixEval31_prefix_eq f w (append_assoc31 (.cons (b m t) (.nil m)) (.cons a u) v).symm

#print axioms Vary31.sum
#print axioms matrixEval31_prefix_eq
#print axioms matrixEval31_vary_prefix
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
