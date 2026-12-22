import HigherReconstruction.DiagonalAngularCFScalarAST
import HigherReconstruction.DiagonalAngularCFScalarTensor
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend.Scalar
open HigherReconstruction HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarCoderivation HigherReconstruction.BarTriangular
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Weight (Key)
open scoped Classical
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1500000
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k h I : Type} [Field k] [Field h]
  [Fintype I] [DecidableEq I] [CharZero k] [CharZero h]
variable {P : Palette k I} {Q : Palette h I}

structure Coherent (f : k →+* h) (P : Palette k I) (Q : Palette h I) where
  index : E P ≃ E Q
  period : ∀ i, (index i).2 = i.2
  grade : ∀ i, susp Q (index i) = susp P i
  monomial : ∀ i, Q.basic (index i) = Coefficients.map (I:=I) f (P.basic i)

namespace Coherent
variable {f : k →+* h} (C : Coherent f P Q)

omit [CharZero k] [CharZero h] in
theorem sparse_single {S : Type} (i : S) (t : k) :
    sparse f (Finsupp.single i t) = Finsupp.single i (f t) := by
  ext j
  by_cases e : j = i
  · subst j; simp
  · simp [Finsupp.single_eq_of_ne e]

omit [CharZero k] [CharZero h] in
theorem changeBasis_single {S T : Type} (e : S ≃ T) (i : S) (t : k) :
    changeBasis f e (Finsupp.single i t) = Finsupp.single (e i) (f t) := by
  rw [changeBasis,sparse_single]
  exact Finsupp.domLCongr_single e i (f t)

theorem repr_map (x : Exterior k I) :
    Q.basic.repr (Coefficients.map (I:=I) f x) = changeBasis f C.index (P.basic.repr x) := by
  obtain ⟨y,rfl⟩ := P.basic.repr.symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction y using Finsupp.induction with
  | zero => simp
  | single_add i t y hi hn ih =>
    rw [map_add,map_add,map_add,ih]
    have H (u v : E P →₀ k) : changeBasis f C.index (u+v) =
        changeBasis f C.index u+changeBasis f C.index v := by
      unfold changeBasis
      rw [map_add,map_add]
    rw [H,changeBasis_single]
    congr 1
    rw [Module.Basis.repr_symm_single,Coefficients.scalar_smul,← C.monomial,map_smul,
      Module.Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem degree_lift {b m : ℕ} (j : Fin (b+1) → Key I) (w : Fin m → E P) :
    exactDegree Q j (C.index ∘ w) = exactDegree P j w := by
  funext t
  cases t with
  | inl i => rfl
  | inr l => exact congrArg (·+1) (C.grade (w l))

theorem sample_lift {b m : ℕ} (o : Weight.Labels I) (j : Fin (b+1) → Key I) (w : Fin m → E P) :
    sample o j (C.index ∘ w) = Coefficients.map (I:=I) f ∘ sample o j w := by
  funext t
  cases t with
  | inl i =>
    simp only [sample,Sum.elim_inl,Function.comp_apply,aerialInput,
      Coefficients.period_smul,Coefficients.wedge_eq]
  | inr l => exact C.monomial (w l)

theorem term_lift {b m : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I)
    (j : Fin (b+1) → Key I) (w : Fin m → E P) (t : Top b m) (c : Colour b m I) :
    contribution Q o j (C.index ∘ w) ((A.changeScalar f).volumes b m) t c =
      Coefficients.map (I:=I) f (contribution P o j w (A.volumes b m) t c) := by
  rw [show contribution P o j w (A.volumes b m) t c =
      Coefficients.value P A o j (exactDegree P j w) (frame t) c (sample o j w) from rfl,
    Coefficients.value_map P Q f, ← C.sample_lift o j w,← C.degree_lift j w]
  rfl

theorem integral_lift {b m : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I)
    (j : Fin (b+1) → Key I) (w : Fin m → E P) :
    integral Q o j (C.index ∘ w) ((A.changeScalar f).volumes b m) =
      Coefficients.map (I:=I) f (integral P o j w (A.volumes b m)) := by
  rw [integral,integral,map_sum]
  exact Finset.sum_congr rfl fun i _ => C.term_lift A o j w _ _

theorem twist_lift (w : List (E P)) :
    twist (susp Q) (w.map C.index) = twist (susp P) w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons,twist,List.length_map,C.grade,ih]

theorem top_lift (A : Star.Analytic K k) (o : Weight.Labels I) (js : List (Key I)) :
    Lift f C.index (top o P A.volumes js) (top o Q (A.changeScalar f).volumes js) := by
  intro w
  cases js with
  | nil => simp [top]
  | cons j l =>
    have aux {b m n : ℕ} (a : Fin (b+1) → Key I) (x : Fin m → E P)
        (y : Fin n → E Q) (h : n = m) (e : ∀ i, y i = C.index (x (Fin.cast h i))) :
        Q.basic.repr (integral Q o a y ((A.changeScalar f).volumes b n)) =
          changeBasis f C.index (P.basic.repr (integral P o a x (A.volumes b m))) := by
      subst n
      rw [show y = C.index ∘ x from funext e,C.integral_lift,C.repr_map]
    exact aux (j::l).get w.get (w.map C.index).get (List.length_map _)
      (by intro i; simp [List.get_eq_getElem])

theorem row9_lift (A : Star.Analytic K k) (o : Weight.Labels I) (js : List (Key I)) :
    Lift f C.index (row9 o P A.volumes js) (row9 o Q (A.changeScalar f).volumes js) := by
  have eu {l : Type} [Field l] [CharZero l] (D : Palette l I) (V : Volumes K l) :
      row9 o D V js = move (susp D) (top o D V js) := by
    rw [raw9,undo]
    exact (shunt_twice (susp D) _).symm
  rw [eu P,eu Q]
  intro w
  change koszulSign h (twist (susp Q) (w.map C.index)) • _ =
    changeBasis f C.index (koszulSign k (twist (susp P) w) • _)
  rw [C.twist_lift,changeBasis_smul,sign_map,C.top_lift A o js w]

theorem mu_lift : Lift f C.index (μ P) (μ Q) := by
  intro w
  match w with
  | [] | [_] | _::_::_::_ => simp [μ]
  | [i,j] =>
    simp only [List.map_cons,List.map_nil,μ,C.monomial,← map_mul,C.repr_map]

theorem component_lift (A : Star.Analytic K k) (o : Weight.Labels I) (js : List (Key I)) :
    Lift f C.index (component A o P js) (component (A.changeScalar f) o Q js) := by
  by_cases hj : js = []
  · subst js
    simpa only [zero_component] using C.mu_lift
  rw [component,component,if_neg hj,if_neg hj,← List.ofFn_get js,Grid.Sym.average_at,Grid.Sym.average_at]
  intro w
  simp only [Pi.smul_apply,Finset.sum_apply,changeBasis_smul,changeBasis_sum,map_inv₀,map_natCast,
    Grid.Sym.orientation,show ∀ z, f (Weight.χ k z) = Weight.χ h z from sign_map f,
    show ∀ k', row9 o Q (A.changeScalar f).volumes k' (w.map C.index) =
      changeBasis f C.index (row9 o P A.volumes k' w) from fun k' => C.row9_lift A o k' w]

#print axioms top_lift
#print axioms row9_lift
#print axioms mu_lift
#print axioms component_lift

#print axioms term_lift
#print axioms integral_lift
#print axioms twist_lift
#print axioms repr_map
#print axioms degree_lift
#print axioms sample_lift
end Coherent
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend.Scalar
end
