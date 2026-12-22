import HigherReconstruction.HHAngularGraphMixed
import HigherReconstruction.DiagonalNormalSingletonProfile
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

/- The one-aerial graph has exactly one arrow into each real vertex.
   Its edge order is the real-vertex order, independent of the derivative labels. -/
def down (n : ℕ) : Slot 0 n ≃ Fin n where
  toFun := Sum.elim (fun t => Fin.elim0 t.1) id
  invFun := Sum.inr
  left_inv := by
    rintro (⟨i,_⟩|i)
    · exact Fin.elim0 i
    · rfl
  right_inv _ := rfl

def graph (n : ℕ) : Graph 0 n where
  src _ := 0
  dst e := .inr (down n e)
  proper _ := by simp
  simple := by
    intro e f h
    exact (down n).injective (Sum.inr.inj (congrArg Prod.snd h))

def inputs (n : ℕ) : Vertex 0 n → List (Slot 0 n) :=
  Sum.elim (fun _ => []) (fun i => [.inr i])

theorem distinct (t : Vertex 0 n) : (inputs n t).Nodup := by
  cases t <;> simp [inputs]

theorem incidence (t : Vertex 0 n) (e : Slot 0 n) :
    e ∈ inputs n t ↔ (graph n).dst e = t := by
  rcases e with ⟨i,_⟩|i
  · exact Fin.elim0 i
  cases t <;> simp [inputs,graph,down]

def vertexOrder (n : ℕ) : List (Vertex 0 n) :=
  (.inl 0) :: List.ofFn (Sum.inr : Fin n → Vertex 0 n)

theorem unique (n : ℕ) : (vertexOrder n).Nodup := by
  rw [vertexOrder,List.nodup_cons]
  exact ⟨by simp [List.mem_ofFn],List.nodup_ofFn.mpr Sum.inr_injective⟩

theorem complete (n : ℕ) : (vertexOrder n).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro t
  rw [List.mem_toFinset,vertexOrder,List.mem_cons,List.mem_ofFn]
  cases t with
  | inl i => exact Or.inl (congrArg Sum.inl (show i = 0 by omega))
  | inr i => exact Or.inr ⟨i,rfl⟩

theorem form_at (x : Chart K 0 n) (i : Fin n) :
    (graph n).rows x (.inr i) (.inr i) = 2 / (x (.inr i)^2 + 1) := by
  change form x (Pi.single (.inr i) 1) 0 (.inr i) = _
  rw [form,speed_ground]
  simp [dArg,radius,point,tangent,aerial,bar]
  ring

theorem matrix (x : Chart K 0 n) :
    (graph n).rows x = Matrix.diagonal (fun e => 2 / (x e ^ 2 + 1)) := by
  ext e f
  by_cases h : e = f
  · subst f
    rw [Matrix.diagonal_apply_eq]
    rcases e with ⟨i,_⟩|i
    · exact Fin.elim0 i
    exact form_at x i
  rw [Matrix.diagonal_apply_ne _ h]
  rcases f with ⟨i,_⟩|i
  · exact Fin.elim0 i
  exact form_ground x i _ _ (fun t => h ((down n).injective (Sum.inr.inj t)))

theorem determinant (x : Chart K 0 n) :
    ((graph n).rows x).det = ∏ i : Fin n, 2 / (x (.inr i)^2 + 1) := by
  rw [matrix,Matrix.det_diagonal]
  exact Fintype.prod_equiv (down n).symm _ _ (fun _ => rfl) |>.symm

omit [CharZero k] in
theorem weight [LinearOrder K] (μ : Measure K k 0 n) :
    μ.weight (graph n) =
      μ.scalar (μ.integrate (fun x => ∏ i : Fin n, 2 / (x.val (.inr i)^2 + 1))) := by
  rw [Measure.weight]
  exact congrArg μ.scalar (congrArg μ.integrate (funext fun x => determinant x.val))

#print axioms graph
#print axioms incidence
#print axioms unique
#print axioms complete
#print axioms determinant
#print axioms weight

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

