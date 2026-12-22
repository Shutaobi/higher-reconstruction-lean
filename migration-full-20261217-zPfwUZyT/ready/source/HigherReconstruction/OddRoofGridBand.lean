import HigherReconstruction.OddRoofGridDelta
/-! The monomial extension may be evaluated in any finite band
containing the word cut. All terms newly exposed by enlarging that
band are forced to vanish by the actual Taylor estimate. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

variable {R : Table P} (hW : 1 < W) (x : LP k I)

theorem run_quad (R : Table P) (m n : ℕ) (js : List (Key I)) (w : List (E P)) :
    run hW m P (List.replicate n (1,x)) R js w =
      quad (keys I hW 1 m) x n (fun ks => R (js++ks) w) := by
  induction n generalizing js with
  | zero =>
    change R js w = R (js++[]) w
    rw [List.append_nil]
  | succ n ih =>
    rw [List.replicate_succ,run,LinearMap.comp_apply,quad_cons]
    change (∑ i ∈ keys I hW 1 m, Weight.entry i x •
      run hW m P (List.replicate n (1,x)) R (js++[i])) w = _
    rw [sum_apply]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply,ih]
    simp only [List.append_assoc,List.singleton_append]

omit [Fintype I] [DecidableEq I] in
theorem index_one (h : ∀ i ∈ js, deg i=1) : index js = 1 := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    have hr := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    unfold index at *
    rw [List.map_cons,List.sum_cons,h _ List.mem_cons_self,sub_self,zero_add,hr]

variable [CharZero k] (g : Certified W R)

theorem repeat_quad (n : ℕ) (w : List (E P)) {m : ℕ}
    (hm : cutoff I W 1 w.length ≤ m) :
    (series hW g).U (List.replicate n (1,x)) w =
      quad (keys I hW 1 m) x n (fun ks => R ks w) := by
  let r := cutoff I W 1 w.length
  have e : out (List.replicate n (1,x)) = 1 := out_repeat x n []
  change extend hW R (List.replicate n (1,x)) w = _
  rw [extend,e,eval,run_quad]
  simp only [List.nil_append]
  apply quad_subset
  · intro j hj
    obtain ⟨hd,hj',hb⟩ := mem_keys.mp hj
    exact mem_keys.mpr ⟨hd,hj',by omega⟩
  intro js _ hj bad
  obtain ⟨j,hj',ht⟩ := bad
  obtain ⟨d,t,_⟩ := mem_keys.mp (hj j hj')
  have hu : (r:ℤ) < Weight.wt W j :=
    lt_of_not_ge (fun e' => ht (mem_keys.mpr ⟨d,t,e'⟩))
  have hg : Good W js := fun i hi => (mem_keys.mp (hj i hi)).2.1
  have hle : (r:ℤ)+1 ≤ depth W js := by have := hg.le hj';omega
  have h := g.estimate js hg
  rw [index_one (fun i hi => (mem_keys.mp (hj i hi)).1)] at h
  exact word_vanish P (tail_mono P hle h) w le_rfl

#print axioms run_quad
#print axioms index_one
#print axioms repeat_quad
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
