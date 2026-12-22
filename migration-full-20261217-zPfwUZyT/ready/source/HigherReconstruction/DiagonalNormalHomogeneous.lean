import HigherReconstruction.DiagonalNormalVectorLift
import HigherReconstruction.DiagonalNormalDirect
import HigherReconstruction.DiagonalNormalFaithfulness
import HigherReconstruction.DiagonalNormalHom
import HigherReconstruction.DiagonalNormalSmallExact
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian
namespace Small
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

variable (P : Pieces k A) {p : ℤ}

omit [DecidableEq I] [CharZero k] in
theorem all_single {U : Submodule k (Space k A I n)}
    (on : ∀ (m : Cell I n) (a b : A), single m a b ∈ U) (z : Space k A I n) : z ∈ U := by
  have e : U.mkQ = 0 := space_ext fun m a b => (Submodule.Quotient.mk_eq_zero U).mpr (on m a b)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun e z)

omit [DecidableEq I] [CharZero k] in
theorem exhaustive (n : ℕ) : (⨆ p, grade (I:=I) P n p) = ⊤ := by
  refine top_unique fun z _ => all_single ?_ z
  intro m x y
  refine P.all (fun a => single m a y ∈ ⨆ p, grade P n p) x ?_ ?_ ?_
  · intro r a ha
    refine P.all (fun b => single m a b ∈ ⨆ p, grade P n p) y ?_ ?_ ?_
    · intro s b hb
      exact (le_iSup (grade P n) _) (single_grade P m ha hb rfl)
    · simp [single]
    · intro b c hb hc
      rw [← unit_single,TensorProduct.tmul_add,map_add]
      exact Submodule.add_mem _ hb hc
  · simp [single]
  · intro a b ha hb
    rw [← unit_single,TensorProduct.add_tmul,map_add]
    exact Submodule.add_mem _ ha hb


def weigh (n : ℕ) (f : ℤ → k) : Module.End k (Space k A I n) :=
  extend (fun m => (unitAt m).comp (TensorProduct.lift
    (P.fromDegree (W:=A →ₗ[k] A ⊗[k] A) fun r =>
      (TensorProduct.mk k A _).compl₂ (P.byDegree (fun s => f (r+(m.count none:ℤ)+s))))))

omit [DecidableEq I] [CharZero k] in
theorem weigh_at (f : ℤ → k) {z : Space k A I n} (hz : z ∈ grade P n p) :
    weigh P n f z = f p • z := by
  suffices h : grade P n p ≤ LinearMap.ker (weigh P n f - f p • LinearMap.id) from
    sub_eq_zero.mp (h hz)
  apply Submodule.span_le.mpr
  rintro _ ⟨m,x,y,r,s,hx,hy,e,rfl⟩
  change weigh P n f (single m x y) - f p • single m x y = (0 : Space k A I n)
  rw [weigh,extend_single,LinearMap.comp_apply,TensorProduct.lift.tmul,P.fromDegree_at _ hx]
  change unitAt m (x ⊗ₜ[k] (P.byDegree _) y) - _ = 0
  rw [P.weighted _ hy,e,TensorProduct.tmul_smul,map_smul,unit_single,sub_self]

omit [DecidableEq I] [CharZero k] in
theorem disjoint (n : ℕ) : iSupIndep (grade (I:=I) P n) := by
  intro p
  apply Submodule.disjoint_def.mpr
  intro z hz h
  let f (q : ℤ) : k := if q=p then 1 else 0
  have kill : weigh P n f z = 0 := by
    refine Submodule.iSup_induction (fun q => ⨆ (_ : q ≠ p), grade P n q)
      (motive:=fun x => weigh P n f x = 0) h ?_ (map_zero _) ?_
    · intro q x hx
      by_cases b : q=p
      · simp only [b,ne_eq,not_true_eq_false,iSup_false,Submodule.mem_bot] at hx
        simp [hx]
      · have H : x ∈ grade P n q := (show (⨆ (_ : q ≠ p), grade (I:=I) P n q) ≤ grade P n q from iSup_le fun _ => le_rfl) hx
        rw [weigh_at P _ H,show f q=0 from if_neg b,zero_smul]
    · intro x y hx hy;rw [map_add,hx,hy,zero_add]
  rwa [weigh_at P _ hz,show f p=1 from if_pos rfl,one_smul] at kill

omit [DecidableEq I] [CharZero k] in
theorem grading (n : ℕ) : DirectSum.IsInternal (grade (I:=I) P n) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (disjoint P n) (exhaustive P n)

omit [DecidableEq I] [CharZero k] in
theorem lift_mem {F : Space k A I (n+1) →ₗ[k] Space k A I n}
    (hF : ∀ {q x}, x ∈ grade P (n+1) q → F x ∈ grade P n (q+1))
    {z : Space k A I n} (hz : z ∈ grade P n p) (h : ∃ w, F w = z) :
    ∃ w, w ∈ grade P (n+1) (p-1) ∧ F w = z :=
  Components.lift (exhaustive P (n+1)) (grading P n) F 1 hF (p:=p-1) (by simpa using hz) h

omit [DecidableEq I] [CharZero k] in
theorem mult_mem {z : Space k A I 0} (hz : z ∈ grade P 0 p) : mult 0 z ∈ P.G p := by
  refine bySingle P _ _ hz ?_
  intro m a b r s ha hb eq
  rw [mult_apply]
  have e : m.count none = 0 := by rw [Cell.blank_eq m];rfl
  rw [e,Nat.cast_zero,add_zero] at eq
  exact eq ▸ P.times ha hb

#print axioms exhaustive
#print axioms grading
#print axioms mult_mem
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian
namespace Small
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

variable {p : ℤ}

theorem graded_positive {z : ModuleAt k I (n+1)}
    (hz : z ∈ grade (evenBar k I) (n+1) p) :
    derivative k I n z = 0 ↔ ∃ w, w ∈ grade (evenBar k I) (n+2) (p-1) ∧
      derivative k I (n+1) w = z := by
  constructor
  · intro h
    exact lift_mem _ (F:=derivative k I _) (fun g => derivative_mem g rfl) hz ((positive z).mp h)
  · rintro ⟨w,_,rfl⟩;exact derivative_square w

theorem graded_zero {z : ModuleAt k I 0} (hz : z ∈ grade (evenBar k I) 0 p) :
    mult 0 z = 0 ↔ ∃ w, w ∈ grade (evenBar k I) 1 (p-1) ∧ derivative k I 0 w = z := by
  constructor
  · intro h
    exact lift_mem _ (F:=derivative k I _) (fun g => derivative_mem g rfl) hz ((at_zero z).mp h)
  · rintro ⟨w,_,rfl⟩;exact derivative_kernel w

theorem graded_onto {a : Exterior k I} (ha : a ∈ (evenBar k I).G p) :
    ∃ z : ModuleAt k I 0, z ∈ grade (evenBar k I) 0 p ∧ mult 0 z = a := by
  refine ⟨single (Cell.blank I) a 1, single_grade _ _ ha (evenBar k I).unit ?_,?_⟩
  · change p + (↑(0:ℕ):ℤ) + 0 = p
    simp
  · rw [mult_apply,mul_one]

#print axioms graded_positive
#print axioms graded_zero
#print axioms graded_onto
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
