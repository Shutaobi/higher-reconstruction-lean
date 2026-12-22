import HigherReconstruction.DiagonalWalkFiniteMatrixEvalPrefix31

/-! The full finite sum over composable matrix lifts has exactly the
ordinary multilinearity in every matrix slot. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z : S} {i j l t : Unit} {r p n : ℤ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
local notation "B" => (Table.single (matrixAlgebra31 L))

namespace Vary31
variable {V W Z : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [AddCommGroup Z] [Module k Z] {f : V → W}

theorem before (hf : Vary31 k f) (F : Z →ₗ[k] V) : Vary31 k (fun a => f (F a)) := by
  obtain ⟨M,hM⟩ := hf
  exact ⟨M.comp F,fun a => hM (F a)⟩
end Vary31

theorem matrixEval31_vary_current {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (w : Walk B i j) (h : v.deg+(p-1+w.deg)+r=n) :
    Vary31 k (fun a : MatrixDegree31 L p => matrixEval31 (x:=x) (n:=n) f v (.cons (z:=l) a w) h) := by
  have he (m : S) : (v.deg+(p-1+(nil (L:=L) m).deg))+w.deg+r=n := by rw [deg_nil]; omega
  let F (m : S) (a : MatrixDegree31 L p) := matrixEval31 (x:=x) (n:=n) f
       (v.append (.cons (a m y) (.nil m))) w (by rw [deg_append,deg_cons]; exact he m)
  have hF (m : S) : Vary31 k (F m) :=
    (matrixEval31_vary_prefix (x:=x) hf v w (.nil m) (he m)).before (matrixRead31 L m y p)
  exact (Vary31.sum F hF).congr (fun a => (matrixEval31_cons (x:=x) f v a w h).symm)

theorem matrixEval31_vary_suffix {f : TermsAt L r} (hf : Multilinear f)
    (u : Walk B j l) (w : Walk B i t) :
    ∀ {y : S} (v : Walk L y z) (h : v.deg+(u.deg+(p-1+w.deg))+r=n),
      Vary31 k (fun a : MatrixDegree31 L p =>
        matrixEval31 (x:=x) (n:=n) f v (u.append (.cons a w)) (by rw [deg_append,deg_cons]; exact h)) := by
  induction u with
  | nil =>
      intro y v h
      have he : v.deg+(p-1+w.deg)+r=n := by rw [deg_nil,zero_add] at h; exact h
      exact matrixEval31_vary_current (x:=x) (l:=j) hf v w he
  | cons b u ih =>
      rename_i q
      intro y v h
      let v' (m : S) := v.append (.cons (b m y) (.nil m))
      have hv' (m : S) : (v' m).deg=v.deg+(q-1+0) := by
        dsimp [v']
        rw [deg_append,deg_cons,deg_nil]
      have h' (m : S) : (v' m).deg+(u.deg+(p-1+w.deg))+r=n := by
        rw [hv']
        rw [deg_cons] at h
        omega
      let F (m : S) (a : MatrixDegree31 L p) := matrixEval31 (x:=x) (n:=n) f (v' m)
        (u.append (.cons a w)) (by rw [deg_append u (.cons a w),deg_cons a w]; exact h' m)
      have hF (m : S) : Vary31 k (F m) := ih (v' m) (h' m)
      refine (Vary31.sum F hF).congr (fun a => ?_)
      have he : v.deg+(q-1+(u.append (.cons a w)).deg)+r=n := by
        rw [deg_append u (.cons a w),deg_cons a w]
        rw [deg_cons b u] at h
        omega
      exact (matrixEval31_cons (x:=x) f v b (u.append (.cons a w)) he).symm

theorem matrixExtendTerms31_multilinear {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (matrixExtendTerms31 f) := by
  intro a b c d p n v u h
  have he (y : S) : (nil (L:=L) y).deg+(v.deg+(p-1+u.deg))+r=n := by rw [deg_nil,zero_add]; exact h
  let F (x y : S) : MatrixDegree31 L p →ₗ[k] (L.hom x y).X n :=
    (matrixEval31_vary_suffix (x:=x) hf v u (.nil y) (he y)).choose
  refine ⟨{ toFun := fun a x y => F x y a
            map_add' := by intro a b; funext x y; exact map_add (F x y) a b
            map_smul' := by intro c a; funext x y; exact map_smul (F x y) c a }, fun a => ?_⟩
  funext x y
  exact (matrixEval31_vary_suffix (x:=x) hf v u (.nil y) (he y)).choose_spec a

#print axioms matrixEval31_vary_current
#print axioms matrixEval31_vary_suffix
#print axioms matrixExtendTerms31_multilinear
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
