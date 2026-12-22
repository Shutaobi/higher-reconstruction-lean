import HigherReconstruction.DiagonalSection31DROriginalCompletedAllPullAt31

/-! Flat, compatible cut tuples on the original completed MC spaces.
The simplex operator is the literal form map on each finite window;
the original completion gives the natural pointwise equivalences. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open scoped TensorProduct
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex (locus)
variable {k : Type} [Field k] (A : Ops k) {n l : ℕ}

def flatPullAt31 (θ : Fin (l+1) → Fin (n+1)) (z : A.Sections n) (m : ℕ)
    (a : Fin (l+1)) : (A.D (-(a.val:ℤ)+1)).G m ⊗[k] ↥(piece k l a.val) :=
  (pullPiece k θ (a.val:ℤ)).lTensor ((A.D (-(a.val:ℤ)+1)).G m)
    (if h : a.val<n+1 then z.val m ⟨a.val,h⟩ else 0)

def flatPull31 (θ : Fin (l+1) → Fin (n+1)) (z : A.Sections n) : A.Sections l :=
  ⟨A.flatPullAt31 θ z, by
    intro i j hij a
    let G := A.D (-(a.val:ℤ)+1)
    let U := ↥(piece k n (a.val:ℤ))
    let V := ↥(piece k l (a.val:ℤ))
    let F : U →ₗ[k] V := pullPiece k θ _
    let D : G.G j →ₗ[k] G.G i := G.down i j hij
    unfold flatPullAt31
    change D.rTensor V (F.lTensor (G.G j)
      (if h : a.val<n+1 then z.val j ⟨a.val,h⟩ else 0)) =
      F.lTensor (G.G i) (if h : a.val<n+1 then z.val i ⟨a.val,h⟩ else 0)
    by_cases ha : a.val<n+1
    · rw [dif_pos ha, dif_pos ha]
      let a' : Fin (n+1) := ⟨a.val,ha⟩
      have H := lr_comm (U:=U) (V:=V) G.G G.down F i j hij (z.val j a')
      exact H.trans (congrArg (F.lTensor (G.G i)) (z.property i j hij a'))
    · simp only [dif_neg ha, map_zero]⟩

variable [CharZero k]

theorem completed_flatPull31 (θ : Fin (l+1) → Fin (n+1)) (x : A.Zero n) :
    A.flatPull31 θ (A.completed n x) = A.completed l (A.restrict θ x) := by
  apply Subtype.ext
  funext m a
  exact (A.completed_restrict_at31 θ x m a).symm

theorem flatPull_cutSolution31 (θ : Fin (l+1) → Fin (n+1)) {z : A.Sections n}
    (hz : ∀ m, A.cutSolution (z.val m)) :
    ∀ m, A.cutSolution ((A.flatPull31 θ z).val m) := by
  let x := (A.completed n).symm z
  have e : A.completed n x = z := (A.completed n).apply_symm_apply z
  rw [← e] at hz
  rw [← e, A.completed_flatPull31]
  exact (A.completed_iff (A.restrict θ x)).mp
    (A.mc_pull θ ((A.completed_iff x).mpr hz))

def flatMCSet31 : SetData where
  obj n := {z : A.Sections n // ∀ m, A.cutSolution (z.val m)}
  pull u z := ⟨A.flatPull31 u z.val, A.flatPull_cutSolution31 u z.property⟩
  id z := by
    apply Subtype.ext
    change A.flatPull31 _ z.val = z.val
    obtain ⟨x, hx⟩ := (A.completed _).surjective z.val
    rw [← hx, A.completed_flatPull31]
    exact congrArg (A.completed _) (A.restrict_id x)
  comp u v z := by
    apply Subtype.ext
    change A.flatPull31 u (A.flatPull31 v z.val) = A.flatPull31 (v.comp u) z.val
    obtain ⟨x, hx⟩ := (A.completed _).surjective z.val
    simp only [← hx, A.completed_flatPull31]
    exact congrArg (A.completed _) (A.restrict_comp u v x)

/-- Its degreewise equivalences are the pre-existing `completedMC`. -/
def flatMCCompare31 : Map (locus A) (A.flatMCSet31) where
  app n := A.completedMC n
  natural u x := Subtype.ext (A.completed_flatPull31 u x.val)

#print axioms flatPull31
#print axioms completed_flatPull31
#print axioms flatPull_cutSolution31
#print axioms flatMCSet31
#print axioms flatMCCompare31
end HigherReconstruction.HRForms.Ops
end
