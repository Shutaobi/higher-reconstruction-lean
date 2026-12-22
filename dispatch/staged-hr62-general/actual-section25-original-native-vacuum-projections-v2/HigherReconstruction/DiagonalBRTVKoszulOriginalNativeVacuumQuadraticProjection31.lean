import HigherReconstruction.MBClean
import HigherReconstruction.KGDiff
import HigherReconstruction.HHBarDGCore
import HigherReconstruction.HHBarLiftUnit

/-! The target quadratic evaluation at a particular occurrence of the
original vacuum. Only the existing unital Taylor-map conditions and the
actual suspended vacuum degree are used. This is the finite-cut argument
of HHBarBareUnit with its dependency on a completed source Model removed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))

private theorem vacuumSumOnce31 {I V : Type*} [AddCommGroup V] (F : I → V) {l : List I} (nd : l.Nodup)
    (i : I) (mem : i ∈ l) (zero : ∀ j ∈ l, j ≠ i → F j = 0) :
    (l.map F).sum = F i := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    obtain ⟨hj,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with h|h
    · subst j
      have z : (l.map F).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        exact zero x (List.mem_cons_of_mem _ hx) (by intro e; exact hj (e ▸ hx))
      rw [z, add_zero]
    · have ne : j ≠ i := by intro e; exact hj (e.symm ▸ h)
      rw [zero j List.mem_cons_self ne, zero_add, ih nd' h]
      exact fun x hx => zero x (List.mem_cons_of_mem _ hx)

private theorem vacuumSplit31 {L : Words k (Sigma (J I)) →ₗ[k] (X).T}
    (a : DGSide.Lift.Unital vac L)
    {l r x y : List (Sigma (J I))} (eq : x ++ y = l ++ vac::r)
    (hx : L (word x) ≠ 0) (hy : L (word y) ≠ 0) :
    (l = [] ∧ x = [vac] ∧ y = r) ∨ (r = [] ∧ x = l ∧ y = [vac]) := by
  rcases List.append_eq_append_iff.mp eq with ⟨t,el,ey⟩|⟨t,ex,er⟩
  · subst y
    have small : ¬ 2 ≤ (t++vac::r).length := fun h => hy (a.higher _ (by simp) h)
    rw [List.length_append,List.length_cons] at small
    have zt : t = [] := List.length_eq_zero_iff.mp (by omega)
    have zr : r = [] := List.length_eq_zero_iff.mp (by omega)
    right
    simp_all
  · cases t with
    | nil =>
      simp only [List.append_nil,List.nil_append] at ex er
      subst x y
      have small : ¬ 2 ≤ (vac::r).length := fun h => hy (a.higher _ (by simp) h)
      have zr : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small;omega)
      exact Or.inr ⟨zr,rfl,by rw [zr]⟩
    | cons b t =>
      rw [List.cons_append] at er
      obtain ⟨tag,tail⟩ := List.cons.inj er
      subst b
      subst r
      subst x
      have small : ¬ 2 ≤ (l++vac::t).length := fun h => hx (a.higher _ (by simp) h)
      simp only [List.length_append,List.length_cons] at small
      have zt : t = [] := List.length_eq_zero_iff.mp (by omega)
      have zl : l = [] := List.length_eq_zero_iff.mp (by omega)
      left
      simp [zt,zl]

theorem originalKoszulNative_quadraticVacuumProjection31
    {L : Words k (Sigma (J I)) →ₗ[k] (X).T} (a : DGSide.Lift.Unital vac L)
    (l r : List (Sigma (J I))) :
    DGSide.quadratic g L (word (l ++ vac :: r)) =
      (if !l.isEmpty then koszulSign k (degree g l) • L (word (l++r)) else 0) +
        (if !r.isEmpty then -(koszulSign k (degree g l) • L (word (l++r))) else 0) := by
  have gradeVac : g vac = -1 := rfl
  rw [DGSide.quadratic_word]
  let t := fun p : List (Sigma (J I)) × List (Sigma (J I)) =>
    koszulSign k (degree g p.1) • (L (word p.1) * L (word p.2))
  have zero (p : List (Sigma (J I)) × List (Sigma (J I))) (hp : p ∈ splits (l++vac::r))
      (hl : l = [] → p ≠ ([vac],r)) (hr : r = [] → p ≠ (l,[vac])) : t p = 0 := by
    rcases p with ⟨x,y⟩
    by_cases hx : L (word x) = 0
    · simp [t,hx]
    by_cases hy : L (word y) = 0
    · simp [t,hy]
    rcases vacuumSplit31 a (mem_splits.mp hp) hx hy with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
    · exact (hl e rfl).elim
    · exact (hr e rfl).elim
  cases l with
  | nil =>
    cases r with
    | nil => simp [splits,a.nil]
    | cons b r =>
      have e := vacuumSumOnce31 t (splits_nodup ([]++vac::b::r)) ([vac],b::r)
        (mem_splits.mpr rfl) (fun p hp ne => zero p hp (fun _ => ne) (by simp))
      rw [e]
      simp [t,a.unit,gradeVac,degree,koszulSign]
  | cons b l =>
    cases r with
    | nil =>
      have e := vacuumSumOnce31 t (splits_nodup ((b::l)++[vac])) (b::l,[vac])
        (mem_splits.mpr rfl) (fun p hp ne => zero p hp (by simp) (fun _ => ne))
      rw [e]
      simp [t,a.unit]
    | cons j r =>
      have e : ((splits ((b::l)++vac::j::r)).map t).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
        exact zero p hp (by simp) (by simp)
      rw [e]
      simp

#print axioms originalKoszulNative_quadraticVacuumProjection31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
