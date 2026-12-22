import HigherReconstruction.HHBarSmithPackMarked
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Smith
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {k A B I U V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    {α β : I →₀ ℕ}
namespace Pack
theorem gather_chop (α : I →₀ ℕ) (f : List I → List I → U) :
    collect α (fun w => chop w f) =
    ∑ d ∈ Finset.antidiagonal α, collect d.1 (fun l => collect d.2 (f l)) := gather _ _

theorem map_collect {D : Type*} [FunLike D U V] [AddMonoidHomClass D U V]
    (t : D) (f : List I → U) : t (collect α f) = collect α (fun v => t (f v)) :=
  map_sum t _ _

theorem collect_add (α : I →₀ ℕ) (f g : List I → U) :
    collect α (fun w => f w + g w) = collect α f + collect α g := Finset.sum_add_distrib

theorem collect_list (α : I →₀ ℕ) (p : List A) (f : List I → A → U) :
    collect α (fun w => (p.map (f w)).sum) =
      (p.map fun a => collect α (fun w => f w a)).sum := by
  induction p with
  | nil => simp [collect]
  | cons a p ih =>
    simp only [List.map_cons,List.sum_cons,collect_add,ih]

theorem collect_exchange (α β : I →₀ ℕ) (f : List I → List I → U) :
    collect α (fun l => collect β (f l)) = collect β (fun r => collect α (fun l => f l r)) :=
  Finset.sum_comm

theorem chop_map (v : List A) (g : A → B) (f : List B → List B → U) :
    chop (v.map g) f = chop v (fun l r => f (l.map g) (r.map g)) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih => rw [List.map_cons,chop_cons,ih,chop_cons]; rfl

theorem third_map (v : List A) (g : A → B) (f : List B → List B → List B → U) :
    third (v.map g) f = third v (fun l m r => f (l.map g) (m.map g) (r.map g)) := by
  simp only [third,chop_map]

theorem gather_reverse {R : Type*} [Ring R] (α : I →₀ ℕ) (F G : List I → R) :
    collect α (fun v => chop v (fun l r => F r * G l)) =
      ∑ d ∈ Finset.antidiagonal α, collect d.1 F * collect d.2 G := by
  rw [gather_chop]
  refine Finset.sum_bij' (fun x _ => (x.2,x.1)) (fun x _ => (x.2,x.1))
    (fun x h => Finset.mem_antidiagonal.mpr ((add_comm _ _).trans (Finset.mem_antidiagonal.mp h)))
    (fun x h => Finset.mem_antidiagonal.mpr ((add_comm _ _).trans (Finset.mem_antidiagonal.mp h)))
    (by intros; rfl) (by intros; rfl) ?_
  intro x _
  simp only [collect,Finset.sum_mul,Finset.mul_sum]

#print axioms gather_reverse
#print axioms collect_list
end Pack
end HigherReconstruction.Characteristic.Unfold.Smith
