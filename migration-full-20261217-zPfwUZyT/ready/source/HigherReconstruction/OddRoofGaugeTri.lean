import HigherReconstruction.OddRoofGaugeUnit

/-! Triangularity survives the actual local logarithm. In particular
its unary component raises exterior order, without any assertion that
the entire logarithm has finite arity. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 900000

namespace Gauge
open HigherReconstruction.ContactFormal.BarLog
open scoped TensorProduct
variable {u : A} {c : Co k A} {e : A → ℕ} {L : ℕ}

def Earlier (e : A → ℕ) (v w : List A) : Prop :=
  w.length < v.length ∨ w.length = v.length ∧ exteriorTotal e v < exteriorTotal e w

theorem earlier_trans {v w z : List A} (h : Earlier e v w) (t : Earlier e w z) :
    Earlier e v z := by
  unfold Earlier at *
  omega

variable {N : Module.End k (Words k A)}

theorem earlier_start (h : Triangular N e) (v : List A) :
    N (word v) ∈ Supported k (Earlier e v) := by
  apply (Finsupp.mem_supported k _).mpr
  intro w hw
  exact h _ _ (Finsupp.mem_support_iff.mp hw)

theorem earlier_step (h : Triangular N e) {v : List A} {x : Words k A}
    (hx : x ∈ Supported k (Earlier e v)) : N x ∈ Supported k (Earlier e v) := by
  apply map_mem_of_single
  intro w hw
  have t : Earlier e v (FreeMonoid.toList w) := (Finsupp.mem_supported k x).mp hx hw
  exact supported_imp (earlier_start h (FreeMonoid.toList w)) (fun _ => earlier_trans t)

theorem step_sign (g : A → ℤ) : signOp (k:=k) g 0 = LinearMap.id := by
  apply ext_word
  intro w
  rw [signOp_word,zero_mul,sign_zero,one_smul,LinearMap.id_apply]

variable [CharZero k]

theorem log_earlier (h : Triangular N e) (nil : LocallyNilpotent N) :
    Triangular (logarithm N nil) e := by
  intro w v hw
  have t := log_stable nil (earlier_step h) (earlier_start h v)
  exact (Finsupp.mem_supported k _).mp t
    (show FreeMonoid.ofList w ∈ (logarithm N nil (word v)).support from
      Finsupp.mem_support_iff.mpr hw)

theorem log_unary (h : Triangular N e) (nil : LocallyNilpotent N) (a b : A)
    (hb : b ∈ (Characteristic.read (logarithm N nil) [a]).support) : e a < e b := by
  rw [Finsupp.mem_support_iff,Characteristic.read,corestrict_coeff,coeff_eval] at hb
  have z := log_earlier h nil [b] [a] hb
  simpa [exteriorTotal] using z

theorem log_form (h : Graded g g c) (nil : LocallyNilpotent (deviation c)) :
    Form g 0 (logarithm (deviation c) nil) := by
  refine ⟨fun w => by rw [add_zero]; exact log_grade h nil w,?_⟩
  rw [step_sign]
  apply LinearMap.ext
  intro x
  have e : 1 + deviation c = expand c := by unfold deviation; abel
  apply logarithm_coderivation deconcat (deviation c) _ nil x
  intro y
  rw [e]
  exact LinearMap.congr_fun (expand_is_coalgebra c) y

theorem log_closed (h : Graded g g c) (nil : LocallyNilpotent (deviation c)) :
    pack g 0 (Characteristic.read (logarithm (deviation c) nil)) =
      logarithm (deviation c) nil := (log_form h nil).read_pack

theorem log_nil (c : Co k A) (nil : LocallyNilpotent (deviation c)) :
    Characteristic.read (logarithm (deviation c) nil) [] = 0 := by
  rw [Characteristic.read,log_kill nil (step_empty c),map_zero]

#print axioms log_earlier
#print axioms log_unary
#print axioms log_form
#print axioms log_closed
#print axioms log_nil
end Gauge
end HigherReconstruction.OddRoof.Taylor
