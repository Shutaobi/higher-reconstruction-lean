import HigherReconstruction.HHBarCharHExtPolarFinite
import HigherReconstruction.PeifferCountNatural
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small
open scoped Classical
universe u v w
variable {k : Type u} {h : Type v} [Field k] [Field h] {I J : Type w}
variable [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

theorem inline_change (f : k →+* h) (S : Finset I) (q : P k (Rest S)) :
    MvPowerSeries.map f (inlineP k S q) = inlineP h S (MvPowerSeries.map f q) := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_map]
  unfold inlineP
  rw [substAlgHom_apply,substAlgHom_apply,coeff_subst (safeIn k S),coeff_subst (safeIn h S)]
  change f.toAddMonoidHom (finsum _) = _
  rw [f.toAddMonoidHom.map_finsum (coeff_subst_finite (safeIn k S) q d)]
  apply congrArg finsum
  funext v
  change f (coeff v q * coeff d (v.prod fun s p => (variablesIn k S s)^p)) =
    coeff v (MvPowerSeries.map f q) * coeff d (v.prod fun s p => (variablesIn h S s)^p)
  have H : MvPowerSeries.map f (v.prod fun s e => (variablesIn k S s)^e) =
      v.prod (fun s e => (variablesIn h S s)^e) := by
    rw [Finsupp.prod,map_prod,Finsupp.prod]
    exact Finset.prod_congr rfl fun s _ => by simp [variablesIn]
  rw [map_mul,← H,coeff_map,coeff_map]

theorem splitF_change (f : k →+* h) (y w : J → I) (o : Option I)
    (q : P k (Rest (axes y w o))) :
    MvPowerSeries.map f (splitF y w o q) = splitF y w o (MvPowerSeries.map f q) := by
  simp only [splitF,map_add,map_sum,map_mul,MvPowerSeries.map_X,inline_change]
  have Q : MvPowerSeries.map f (quadratic k o) = quadratic h o := by
    cases o <;> simp [quadratic]
  rw [Q]

namespace Split
variable (D : Split k I J)
def change (f : k →+* h) : Split h I J where
  y := D.y
  w := D.w
  o := D.o
  coord := D.coord
  h := MvPowerSeries.map f D.h
  order := (adic_iff f 3 D.h).mpr D.order

theorem changed_potential (f : k →+* h) :
    (D.change f).potential = MvPowerSeries.map f D.potential :=
  (splitF_change f D.y D.w D.o D.h).symm

theorem changed_parity (f : k →+* h) : (D.change f).o = D.o := rfl

theorem shrink_change (f : k →+* h) (S : Finset I) (q : P k I) :
    MvPowerSeries.map f (shrinkP k S q) = shrinkP h S (MvPowerSeries.map f q) := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_map]
  unfold shrinkP
  rw [substAlgHom_apply,substAlgHom_apply,coeff_subst (safeOut k S),coeff_subst (safeOut h S)]
  change f.toAddMonoidHom (finsum _) = _
  rw [f.toAddMonoidHom.map_finsum (coeff_subst_finite (safeOut k S) q d)]
  apply congrArg finsum
  funext v
  change f (coeff v q * coeff d (v.prod fun s p => (variablesOut k S s)^p)) =
    coeff v (MvPowerSeries.map f q) * coeff d (v.prod fun s p => (variablesOut h S s)^p)
  have H : MvPowerSeries.map f (v.prod fun s e => (variablesOut k S s)^e) =
      v.prod (fun s e => (variablesOut h S s)^e) := by
    rw [Finsupp.prod,map_prod,Finsupp.prod]
    exact Finset.prod_congr rfl fun s _ => by simp only [map_pow,variablesOut]; split <;> simp
  rw [map_mul,← H,coeff_map,coeff_map]

theorem shrink_axis (S : Finset I) (i : I) (hi : i ∈ S) :
    shrinkP k S (X i) = 0 := by
  rw [shrinkP,substAlgHom_apply,subst_X (safeOut k S),variablesOut,dif_neg (not_not.mpr hi)]

theorem splitF_read (y w : J → I) (o : Option I) (q : P k (Rest (axes y w o))) :
    shrinkP k (axes y w o) (splitF y w o q) = q := by
  simp only [splitF,map_add,map_sum,map_mul,shrink_inline]
  have P₀ : ∀ a : J, shrinkP k (axes y w o) (X (y a)) = 0 :=
    fun a => shrink_axis _ _ (mem_axes.mpr (.inl ⟨a,rfl⟩))
  have Q₀ : shrinkP k (axes y w o) (quadratic k o) = 0 := by
    cases o with
    | none => simp [quadratic]
    | some i =>
      rw [quadratic,map_mul,shrink_axis _ _ (mem_axes.mpr (.inr (.inr rfl))),zero_mul]
  simp only [P₀,Q₀,zero_mul,Finset.sum_const_zero,zero_add]

/-- Recover the chosen actual residual series over the same smaller field
from the actual descended full equation and the unchanged split axes. -/
theorem restore_residual (D : Split h I J) (f : k →+* h) (q : P k I)
    (hq : MvPowerSeries.map f q = D.potential) :
    ∃ S : Split k I J, S.y = D.y ∧ S.w = D.w ∧ S.o = D.o ∧
      S.potential = q ∧ (S.change f).potential = D.potential := by
  let r := shrinkP k (axes D.y D.w D.o) q
  have hr : MvPowerSeries.map f r = D.h := by
    rw [show r = shrinkP k (axes D.y D.w D.o) q by rfl,shrink_change,hq]
    exact splitF_read _ _ _ _
  let S : Split k I J := ⟨D.y,D.w,D.o,D.coord,r,(adic_iff f 3 r).mp (hr.symm ▸ D.order)⟩
  have e : S.potential = q := by
    apply series_injective f
    rw [← S.changed_potential, hq]
    change splitF D.y D.w D.o (MvPowerSeries.map f r) = _
    rw [hr]
  exact ⟨S,rfl,rfl,rfl,e,by rw [S.changed_potential,e,hq]⟩

#print axioms shrink_change
#print axioms splitF_read
#print axioms restore_residual
#print axioms inline_change
#print axioms splitF_change
#print axioms changed_potential
#print axioms changed_parity
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end
