import HigherReconstruction.DiagonalAngularStarBinding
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

/-- A Laurent exponent contributes even grading and need not occur in
the sign table. -/
theorem sign_exterior (z : E B) :
    grade (B.basic z) = koszulSign k (B.g z.1 + 1) • B.basic z := by
  rw [B.basic_eq]
  change KoszulWick.sign (period k z.2 • z.1.val) = _ • period k z.2 • z.1.val
  rw [map_smul,B.repr_sign,smul_comm (period k z.2)]

theorem hit (c : Option I) (x : Exterior k I) :
    ((arrow c).hit k).act B x = naked B c (norm x) := by
  cases c with
  | some i => exact (CF.exterior B i x).symm
  | none => rw [arrow,Label.hit,Hit.act,pow_one,du_apply,naked,periodFlag,
      trueRead,reducedEuler_norm]

def hitProduct (c : Fin n → Option I) (w : Fin n → E B) :=
  (List.ofFn fun i => ((arrow (c i)).hit k).act B (B.basic (w i))).prod

def parity (c : Fin n → Option I) (w : Fin n → E B) : ℤ :=
  CF.coord c + tensorCross c (sizes B (signs B w)) + suspend (sizes B (signs B w))

theorem signed_hits (c : Fin n → Option I) (w : Fin n → E B) :
    signedOrder B c (letterTensor (B.basic ∘ w)) =
      koszulSign k (parity B c w) • period k (upper c) • hitProduct B c w := by
  rw [tensor_formula B c (sizes B (signs B w)) (B.basic ∘ w) (fun i => sign_exterior B (w i)),
    unsigned_apply]
  have h : (fun i => trueRead B (c i) (norm ((B.basic ∘ w) i))) =
      fun i => period k (periodFlag (c i)) • ((arrow (c i)).hit k).act B (B.basic (w i)) :=
    funext fun i => by rw [hit]; exact naked_factor B _ _
  rw [h,Laurent_prod]
  rfl

theorem wedge_at (j : Weight.Key I) (w : Fin n → E B) (c : Fin n → Option I) (a : ℤ) :
    Laurent.wedge B (decoration B c a).flags (decoration B c a).order
      (sample o (fun _ => j) w) = aerialInput o k j * hitProduct B c w := by
  rw [Laurent.wedge]
  change (List.map (fun t => incoming B (sample o (fun _ => j) w t)
      ((decoration B c a).flags t)) (vertexOrder n)).prod = _
  rw [vertexOrder,List.map_cons,List.prod_cons,List.map_ofFn]
  rfl

omit [CharZero k] in
theorem input_at (k : Type) [Field k] (m : Cell I n) (b : ℤ × Finset I) :
    aerialInput o k (key m b) = period k b.1 • vector o k b.2 := by
  rw [aerialInput,letters,key,Weight.CellLink.tag_eta _ _ m.once,Weight.CellLink.tag_erase]
  simp only [sub_add_cancel]
  rfl

variable [LinearOrder K] (μ : Measure K k 0 n)

theorem single_term (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → E B)
    (σ : Equiv.Perm (Fin n)) (a : ℤ) :
    ((decoration B (m.word ∘ σ) a).packet μ).apply B (signs B w)
      (sample o (fun _ => key m b) w) =
      μ.weight (graph n) • Weight.χ k a •
        ((period k (key m b).r • vector o k b.2) *
          signedOrder B (m.word ∘ σ) (letterTensor (B.basic ∘ w))) := by
  change (μ.weight (graph n) * (Weight.χ k a * koszulSign k (parity B (m.word ∘ σ) w))) •
      Laurent.wedge B (decoration B (m.word ∘ σ) a).flags
        (decoration B (m.word ∘ σ) a).order (sample o (fun _ => key m b) w) = _
  rw [wedge_at,input_at,signed_hits,upper_reorder,upper_cell,
    ← smul_smul,← smul_smul,mul_smul_comm (koszulSign k _),
    mul_smul_comm (period k _),smul_mul_assoc,smul_mul_assoc,
    ← mul_smul (period k (m.count none:ℤ)),periods]
  rw [show (m.count none:ℤ) + (key m b).r = b.1 by rw [key]; dsimp; omega]

#print axioms hit
#print axioms signed_hits
#print axioms wedge_at
#print axioms input_at
#print axioms single_term

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

