import HigherReconstruction.OddRoofPathSupport

/-! An auxiliary section by zero on noneven inputs. It is intentionally
NOT asserted to be a cochain map. The actual inverse will first apply
this section, then the two-state prism endomorphism and the Reynolds map. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {T : Type*}

def half (a : T × ℤ) : T × ℤ := (a.1,a.2/2)
def round (w : List (T × ℤ)) := (w.map half).map Taylor.twice

theorem half_twice (w : List (T × ℤ)) : (w.map Taylor.twice).map half = w := by
  have h : half ∘ (Taylor.twice (T:=T)) = id := by
    funext a
    exact Prod.ext rfl (show 2*a.2/2 = a.2 by omega)
  rw [List.map_map,h,List.map_id]

theorem round_twice (w : List (T × ℤ)) : round (w.map Taylor.twice) = w.map Taylor.twice := by
  rw [round,half_twice]

omit [CharZero k] in
theorem even_push (v : L k (T × ℤ)) : push Taylor.twice zeroQ v = Unfold.double v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y h j => rw [map_add,h,j,map_add]
  | single a c => rw [push_single,zeroQ,sign_zero,mul_one,double_single]; rfl

open scoped Classical
def sparse : Module.End k (Arrays P) where
  toFun f w := if w = round w then push Taylor.twice zeroQ (f (w.map half)) else 0
  map_add' f t := by
    funext w
    simp only [Pi.add_apply,map_add]
    split <;> simp
  map_smul' c f := by
    funext w
    simp only [Pi.smul_apply,map_smul, RingHom.id_apply]
    split <;> simp

omit [CharZero k] in
theorem sparse_eval (f : Arrays P) (w : List (E P)) :
    sparse P f w = if w = round w then push Taylor.twice zeroQ (f (w.map half)) else 0 := rfl

omit [CharZero k] in
theorem sparse_rel (f : Arrays P) : rel Taylor.twice zeroQ 0 f (sparse P f) := by
  intro w
  rw [deg_zero,zero_add,sign_zero,one_smul,sparse_eval,round_twice,if_pos rfl,half_twice]

theorem sparse_section (f : Arrays P) : restrict P (sparse P f) = f := determined P (sparse_rel P f)

omit [CharZero k] in
theorem sparse_origin {f : Arrays P} {w : List (E P)} {a : E P}
    (ha : a ∈ (sparse P f w).support) :
    ∃ (l : List (E P)) (b : E P), w = l.map Taylor.twice ∧ a = Taylor.twice b ∧ b ∈ (f l).support := by
  classical
  rw [sparse_eval] at ha
  split at ha
  next hw =>
    rw [even_push,Unfold.double,Finsupp.lmapDomain_apply] at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    exact ⟨_,b,hw,rfl,hb⟩
  next => simp at ha

omit [CharZero k] in
theorem sparse_fixed (f : Arrays P) : Fixed (sparse P f) := by
  apply fixed_of_parity
  intro w a ha
  obtain ⟨l,b,rfl,rfl,_⟩ := sparse_origin P ha
  have h : ∀ v : List (E P), degree chargeQ (v.map Taylor.twice) = 2 * degree chargeQ v := by
    intro v
    induction v with
    | nil => simp [degree]
    | cons x l ih =>
      change 2*x.2 + degree chargeQ (l.map Taylor.twice) = 2 * (x.2 + degree chargeQ l)
      rw [ih,mul_add]
  rw [h]
  change (2*b.2)%2=(2*degree chargeQ l)%2
  omega

omit [CharZero k] in
theorem sparse_normal {f : Arrays P} (hf : norm (P.u,0) f) : norm (P.u,0) (sparse P f) := by
  intro w hw
  have h : (P.u,0) ∈ w.map half :=
    List.mem_map.mpr ⟨_,hw,by simp [half]⟩
  rw [sparse_eval,hf _ h,map_zero,ite_self]

omit [CharZero k] in
theorem sparse_grade {p : ℤ} {f : Arrays P} (hf : ArrayGraded (wt false P.g) p f) :
    ArrayGraded (gr P) p (sparse P f) := by
  intro w a ha
  obtain ⟨l,b,rfl,rfl,h⟩ := sparse_origin P ha
  have e : gr P ∘ Taylor.twice = wt false P.g := funext (doubled_degree P.g)
  rw [degree,List.map_map,e,gr,doubled_degree]
  exact hf _ _ h

omit [CharZero k] in
theorem sparse_mem {p : ℤ} {f : Arrays P} (hf : f ∈ evenC P p) : sparse P f ∈ plusC P p :=
  ⟨⟨sparse_normal P hf.1,sparse_grade P hf.2⟩,mem_fixed.mpr (sparse_fixed P f)⟩

omit [CharZero k] in
theorem sparse_filtered {M s : ℤ} {f : Arrays P} (hf : Taylor.Filtered P M s false f) :
    Taylor.Filtered P M s true (sparse P f) := by
  intro w a ha
  obtain ⟨l,b,rfl,rfl,h⟩ := sparse_origin P ha
  rw [weight,(doubled_changes P l b).1,(doubled_changes P l b).2]
  exact hf _ _ h

#print axioms sparse_section
#print axioms sparse_fixed
#print axioms sparse_grade
#print axioms sparse_mem
#print axioms sparse_filtered
end Prism
end Taylor
end HigherReconstruction.OddRoof
