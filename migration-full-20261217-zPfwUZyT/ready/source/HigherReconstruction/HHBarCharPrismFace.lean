import HigherReconstruction.HHBarCharProbes
import HigherReconstruction.HHBarCharPairCycle

/-!
Two end faces and the chain identity on the bridge probes. The terms
in shiftedFaces include both the t-part of the mixed differential
and the t-part on the central arrow. They reappear as constant faces
on the next probe, with the sign needed for an alternating telescope.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}

variable {W : Odd D} (z : Relative W p) (E : StrictUnit D)


def sourceTerm (r n : ℕ) := ev (z.co r) false (loops W n)
def targetTerm (r : ℕ) := ev (z.co r) true []
def primitive (r n : ℕ) := ev (z.co r) true (probe W E n)
def shiftedFaces (r n : ℕ) := D.mul W.x (primitive z E r n) +
  koszulSign k (p+1) • ev (z.co r) true (loops W (n+1))

theorem sourceTerm_apply (r n : ℕ) :
    sourceTerm z r n = symbol (z.restriction false r) (letter W.x ^ n) := by
  rw [sourceTerm,z.agrees, tensor_loops]
  intro a ha
  exact congrArg Prod.snd (List.eq_of_mem_replicate ha)

theorem primitive_grade (r n : ℕ) : Grade g (p-1) (primitive z E r n) := by
  rw [show p-1= -1+p by omega]
  exact z.grade r true _ (probe_degree W E n)

theorem probe_front (r n : ℕ) :
    front D p (z.co r) (probe W E n) = sourceTerm z r n := by
  rw [probe,front,E.theta,E.leftUnit];rfl

theorem probe_back₀ (r : ℕ) :
    back D (z.co r) true (probe W E 0) = koszulSign k (p+1) • targetTerm z r := by
  have e : Grade g (0+p) (targetTerm z r) :=
    z.grade r true [] (show (1 : V k A) ∈ Homogeneous k g 0 from word_grade g [])
  change D.mul (θ g 1 (targetTerm z r)) E.e = _
  rw [E.rightUnit,theta_grade _ e,one_mul,zero_add]

theorem probe_back (r n : ℕ) :
    back D (z.co r) true (probe W E (n+1)) = D.mul W.x (primitive z E r n) := by
  have e : ∀ (w : Path k A) (a : L k A × Bool),
      back D (z.co r) true (w++[a]) = D.mul (θ g 1 (ev (z.co r) true w)) a.1 := by
    intro w a
    cases w with
    | nil => rfl
    | cons c v =>
      rw [List.cons_append,back]
      have h : (c::(v++[a])).getLast (by simp) = a := by
        change ((c::v)++[a]).getLast (by simp) = a
        simp
      have e : (c::(v++[a])).dropLast = c::v := by
        change ((c::v)++[a]).dropLast = _
        rw [List.dropLast_concat]
      rw [h,e]
  rw [probe_snoc,e,← W.central];rfl

variable [CharZero k]

theorem shifted_probe (r n : ℕ) :
    shifted W p (z.co r) true (probe W E n) = shiftedFaces z E r n := by
  rw [shifted,end_probe,W.shear_forward,probe_t,smul_neg,sub_neg_eq_add];rfl

theorem start (r : ℕ) : D.d (primitive z E r 0) =
    koszulSign k (p+1) • (sourceTerm z r 0 - targetTerm z r) -
      previous (fun s => shiftedFaces z E s 0) r := by
  rw [primitive,z.cocycle,probe_front,probe_back₀,probe_d0,smul_zero,zero_add,smul_sub]
  simp only [shifted_probe]

theorem step (r n : ℕ) : D.d (primitive z E r (n+1)) =
    koszulSign k (p+1) • sourceTerm z r (n+1) - shiftedFaces z E r n -
      previous (fun s => shiftedFaces z E s (n+1)) r := by
  rw [primitive,z.cocycle,probe_front,probe_back,probe_d,smul_neg]
  simp only [shifted_probe, shiftedFaces]
  abel

#print axioms primitive_grade
#print axioms start
#print axioms step
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
