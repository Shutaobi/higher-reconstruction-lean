import HigherReconstruction.HHAngularCFRaw9

/- One unsuspended same-frame sign for the extension from u to odd q,
q²=u.  Neither an abstract extension law nor a path is an assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeQCross31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow PolyComparison
open scoped Classical BigOperators
variable {b m : ℕ} {I : Type}

def groundShift (B : Fin m → ℤ) : Vertex b m → ℤ := Sum.elim (fun _ => 0) B

def groundPrefix (B : Fin m → ℤ) (v : Vertex b m) : ℤ :=
  ∑ i : Fin m, if address ((Sum.inr i) : Vertex b m) < address v then B i else 0

private theorem prefix_aerial (B : Fin m → ℤ) (i : Fin (b+1)) :
    groundPrefix B ((Sum.inl i) : Vertex b m) = 0 := by
  unfold groundPrefix
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  change ¬ b+1+j.val < i.val
  have hi := i.isLt
  omega

theorem prefix_ground (B : Fin m → ℤ) (j : Fin m) :
    groundPrefix B ((Sum.inr j) : Vertex b m) = ∑ i : Fin m, if i.val < j.val then B i else 0 := by
  unfold groundPrefix
  simp only [address,Nat.add_lt_add_iff_left]

private theorem aggregate (B : Fin m → ℤ) (v : Vertex b m) :
    (∑ u : Vertex b m, if address u < address v then groundShift B u else 0) = groundPrefix B v := by
  rw [Fintype.sum_sum_type]
  simp [groundShift,groundPrefix]

private theorem body_shift (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (B : Fin m → ℤ) (e : Slot b m) (v : Vertex b m) :
    body G c (fun u => d u + groundShift B u) e v = body G c d e v + groundShift B v := by
  unfold body
  abel_nf
  rw [add_assoc]

private theorem before_shift (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (B : Fin m → ℤ) (e : Slot b m) (v : Vertex b m) :
    before G c (fun u => d u + groundShift B u) e v = before G c d e v + groundPrefix B v := by
  unfold before
  simp_rw [body_shift]
  rw [← aggregate B v, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : address u < address v
  · simp only [if_pos h]
    abel
  · simp only [if_neg h,add_zero]

private theorem operator_shift (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (B : Fin m → ℤ) (e : Slot b m) :
    operator G c (fun u => d u + groundShift B u) e =
      operator G c d e - axisDegree (c e) * groundPrefix B (G.dst e) := by
  unfold operator
  rw [before_shift,before_shift,body_shift,prefix_aerial]
  change _ - _ * (_ + 0 + (_ + 0)) = _
  ring

def spent (G : Graph b m) (c : Colour b m I) (B : Fin m → ℤ) : ℤ :=
  ∑ e : Slot b m, axisDegree (c e) * groundPrefix B (G.dst e)

/-- Exactly the native raw9 exponent, before multiplying the final ground
factors in the Clifford q-algebra. It is not invariant on arbitrary odd powers. -/
theorem native_tensor_shift (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (B : Fin m → ℤ) :
    Unsuspend.tensorExponent G c (fun u => d u + groundShift B u) =
      Unsuspend.tensorExponent G c d - spent G c B := by
  have os (i : Fin (b+1)) :
      originalDegree G c (fun u => d u + groundShift B u) i = originalDegree G c d i := by
    simp [originalDegree,groundShift]
  unfold Unsuspend.tensorExponent spent
  simp_rw [os,operator_shift]
  rw [Finset.sum_sub_distrib]
  abel

/-- The crossing exponent of the ordered original ground factors. -/
def cross (B : Fin m → ℤ) (d : Fin m → ℤ) : ℤ :=
  ∑ j : Fin m, (∑ i : Fin m, if i.val < j.val then B i else 0) * d j

/-- Internal degree left at a ground after precisely its actual incoming
operators. Exterior degree has the same parity: partial_u subtracts two. -/
def leftAt (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ) (j : Fin m) : ℤ :=
  d (.inr j) - ∑ e : Slot b m, if G.dst e = .inr j then axisDegree (c e) else 0

private theorem bucket (G : Graph b m) (c : Colour b m I) (B : Fin m → ℤ) :
    (∑ j : Fin m, groundPrefix B (Sum.inr j : Vertex b m) *
      ∑ e : Slot b m, if G.dst e = .inr j then axisDegree (c e) else 0) = spent G c B := by
  unfold spent
  calc
    _ = ∑ j : Fin m, ∑ e : Slot b m, if G.dst e = .inr j then
          groundPrefix B (Sum.inr j : Vertex b m) * axisDegree (c e) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : G.dst e = .inr j <;> simp [he]
    _ = ∑ e : Slot b m, ∑ j : Fin m, if G.dst e = .inr j then
          groundPrefix B (Sum.inr j : Vertex b m) * axisDegree (c e) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      cases h : G.dst e with
      | inl i => simp [prefix_aerial]
      | inr j => simp [mul_comm]

private theorem cross_left (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (B : Fin m → ℤ) :
    cross B (leftAt G c d) = cross B (fun j => d (.inr j)) - spent G c B := by
  unfold cross leftAt
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← bucket G c B]
  simp_rw [prefix_ground]

/-- Actual bound many-aerial raw9 inputs and its original colour, not a
surrogate ordered graph. For every integral q-power tuple, the TWO signs
differ from the paper's χ(B,d)=Σᵢ<ⱼBᵢdⱼ by the displayed even integer. -/
theorem original_term9_q_cross {k : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    (o : Weight.Labels I) (P : Palette k I) (js : Fin (b+1) → Weight.Key I)
    (w : Fin m → E P) (q : Index (profile js) m) (B : Fin m → ℤ) :
    let G := frame q.val.1
    let c := q.val.2
    let d := exactDegree P js w
    let p := eulerMove o (profile js)
    p + Unsuspend.tensorExponent G c (fun u => d u + groundShift B u) + cross B (leftAt G c d) =
      p + Unsuspend.tensorExponent G c d + cross B (fun j => d (.inr j)) - 2 * spent G c B := by
  dsimp only
  rw [native_tensor_shift,cross_left]
  ring

#print axioms native_tensor_shift
#print axioms original_term9_q_cross
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeQCross31
end
