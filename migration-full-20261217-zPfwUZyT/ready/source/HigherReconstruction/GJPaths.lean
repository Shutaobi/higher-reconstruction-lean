import HigherReconstruction.GJWords

/-!
# The degree-zero slice consists of exactly the unrestricted original words
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

abbrev Vtx := PUnit.{u+1}
abbrev Tag (J : Type u) := Letter Vtx.{u} J
abbrev graph (J : Type u) := gamma (bouquet J)
abbrev Y (J : Type u) := (graph J).Path
abbrev PathArray (k J : Type u) := Y J → k

def path (w : List (Tag J)) : Y J := (bouquetPath J).symm w
def orig (w : List J) : Y J := path (w.map original)
def wtG (w : List (Tag J)) : ℕ := wordDegree (graph J) w

theorem path_to (p : Y J) : path p.arrows = p := (bouquetPath J).symm_apply_apply p

theorem wt_cons (a : Tag J) (w : List (Tag J)) :
    wtG (a::w) = (graph J).deg a + wtG w := rfl

theorem wt_orig (w : List J) : wtG (w.map original) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,wt_cons,ih];rfl

theorem wt_zero {w : List (Tag J)} (hw : wtG w = 0) :
    ∃ u : List J, u.map original = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    rw [wt_cons] at hw
    rcases a with (x|x)|i
    · obtain ⟨u,rfl⟩ := ih (by omega)
      exact ⟨x::u,rfl⟩
    · change 1 + wtG w = 0 at hw;omega
    · change 2 + wtG w = 0 at hw;omega

theorem point_zero {p : Y J} (hp : wtG p.arrows = 0) : ∃ u, p = orig u := by
  obtain ⟨u,h⟩ := wt_zero hp
  exact ⟨u,(path_to p).symm.trans (congrArg path h.symm)⟩

def coeff (k J : Type u) [Field k] : PathArray k J →ₗ[k] (List J → k) :=
  LinearMap.pi (fun w => LinearMap.proj (orig w))

def realize (f : List J → k) (p : Y J) : k := read original f p.arrows

theorem coeff_realize (f : List J → k) : coeff k J (realize f) = f :=
  funext fun w => read_map (tag:=original (I:=Vtx.{u}))
    (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)) f w

#print axioms point_zero
#print axioms coeff_realize
end HigherReconstruction.PCDual.GZ.Jacobi
