import HigherReconstruction.HHPrimitiveCoal
import HigherReconstruction.LHMiddle

noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local

open BarTriangular BarCoderivation BarVariation BarMarked BarNormalizedDefect BarDesuspension
open scoped TensorProduct
universe u
variable {k A B C : Type u} [Field k]

/-- Every antecedent in the stated LH shape is proved for the same raw chart. -/
theorem nativeLHInput_iff_eachFibre43 :
    LHInput k ↔ ∀ (X : Live k) (P : Coordinates X), Nonempty (Fibre P) := by
  constructor
  · intro h X P
    exact h X P (unitClass X) P.raw_degree P.raw_zero P.uncurved
      P.raw_square P.raw_unit P.raw_split
  · intro h X P _ _ _ _ _ _ _
    exact h X P

private theorem onesDegree43 (w : List A) : degree (fun _ : A => (1 : ℤ)) w = (w.length : ℤ) := by
  unfold degree
  induction w with
  | nil => simp
  | cons a w _ => simp [add_comm]

private theorem signCorestriction43 (x : Words k B) :
    corestrict (parity (fun _ : B => (1 : ℤ)) x) = -corestrict x := by
  apply Finsupp.ext
  intro b
  change corestrict (parity (fun _ : B => (1 : ℤ)) x) b = -(corestrict x b)
  rw [corestrict_coeff, coeff_parity, corestrict_coeff]
  simp [degree, koszulSign]

/-- If J acts by (-1)^length, then the Taylor row of J_B F J_A is
-(-1)^length times the original row. This is + in arity one and - in arity two. -/
theorem nativeLHRowConjugate43 (F : Words k A →ₗ[k] Words k B) (w : List A) :
    corestrict (parity (fun _ : B => (1 : ℤ))
      (F (parity (fun _ : A => (1 : ℤ)) (word w)))) =
      -(koszulSign k (w.length : ℤ) • corestrict (F (word w))) := by
  simp only [signCorestriction43, parity_word, onesDegree43, map_smul, smul_neg]

/-- This is not the internal-weight Koszul parity: every letter has weight one. -/
abbrev lhLengthSign43 (k A : Type u) [Field k] : Words k A →ₗ[k] Words k A :=
  parity (fun _ : A => (1 : ℤ))

/-- Normalize the discarded empty Taylor coordinate, even when presented arrays
have a nonzero value there. No nonempty component is discarded. -/
def lhSignedRows43 (f : List A → Letters k B) : List A → Letters k B
  | [] => 0
  | a :: w => -(koszulSign k ((a :: w).length : ℤ) • f (a :: w))

private theorem involution43 :
    (lhLengthSign43 k A).comp (lhLengthSign43 k A) = LinearMap.id := by
  apply HHBarMap.ext_word
  intro w
  change parity (fun _ : A => (1 : ℤ)) (parity (fun _ : A => (1 : ℤ)) (word (k := k) w)) = word w
  rw [parity_word, map_smul, parity_word]
  exact sign_smul_involutive _ _

private theorem parityComm43 (g : A → ℤ) :
    (lhLengthSign43 k A).comp (parity g) = (parity g).comp (lhLengthSign43 k A) := by
  apply HHBarMap.ext_word
  intro w
  simp only [lhLengthSign43, LinearMap.comp_apply, parity_word, map_smul, smul_smul]
  exact congrArg (fun c : k => c • word (k := k) w) (mul_comm _ _)

/-- The actual map on the whole tensor coalgebra, not just on projected rows.
This uses every partition of every word through the native expand uniqueness. -/
theorem nativeLHExpandConjugate43 (f : List A → Letters k B) :
    expand (lhSignedRows43 f) =
      (lhLengthSign43 k B).comp ((expand f).comp (lhLengthSign43 k A)) := by
  let T := (lhLengthSign43 k B).comp ((expand f).comp (lhLengthSign43 k A))
  have hof : expand f (1 : Words k A) = (1 : Words k B) := expand_empty f
  have one : T 1 = 1 := by
    simp only [T, LinearMap.comp_apply, lhLengthSign43, parity_one, hof]
  have co : BarMarked.Coal T :=
    ((parity_coal (k := k) (fun _ : A => (1 : ℤ))).comp
      (show BarMarked.Coal (expand f) from expand_is_coalgebra f)).comp
        (parity_coal (k := k) (fun _ : B => (1 : ℤ)))
  have rows : HHPrimitive.extract T = lhSignedRows43 f := by
    funext w
    change corestrict (lhLengthSign43 k B (expand f (lhLengthSign43 k A (word w)))) = _
    rw [nativeLHRowConjugate43]
    have h := LinearMap.congr_fun (corestrict_expand f) (word w)
    change corestrict (expand f (word w)) = taylor f (word w) at h
    rw [h, taylor_word]
    cases w with
    | nil => simp [lhSignedRows43]
    | cons a w => rfl
  rw [← rows]
  exact HHPrimitive.expand_extract T one co

private theorem preRelative43 {f g d : Words k B →ₗ[k] Words k C}
    (p : Words k A →ₗ[k] Words k B) (hp : BarMarked.Coal p) (hd : Relative f g d) :
    Relative (f.comp p) (g.comp p) (d.comp p) := by
  unfold Relative at hd ⊢
  rw [← LinearMap.comp_assoc, hd, LinearMap.comp_assoc, hp]
  simp only [← LinearMap.comp_assoc, LinearMap.add_comp, ← TensorProduct.map_comp]

private theorem postRelative43 {f g d : Words k A →ₗ[k] Words k B}
    (p : Words k B →ₗ[k] Words k C) (hp : BarMarked.Coal p) (hd : Relative f g d) :
    Relative (p.comp f) (p.comp g) (p.comp d) := by
  unfold Relative at hd ⊢
  rw [← LinearMap.comp_assoc, hp, LinearMap.comp_assoc, hd]
  simp only [← LinearMap.comp_assoc, LinearMap.comp_add, ← TensorProduct.map_comp]

private theorem conjugateOdd43 (g : A → ℤ) (d : Words k A →ₗ[k] Words k A) (hd : Odd g d) :
    Odd g ((lhLengthSign43 k A).comp (d.comp (lhLengthSign43 k A))) := by
  let J := lhLengthSign43 k A
  have cj : BarMarked.Coal J := parity_coal _
  have h₂ : J.comp J = LinearMap.id := involution43
  have hp : J.comp ((parity g).comp J) = parity g := by
    rw [← LinearMap.comp_assoc, show J.comp (parity g) = (parity g).comp J from parityComm43 g,
      LinearMap.comp_assoc, h₂, LinearMap.comp_id]
  have old : Relative LinearMap.id (parity g) d := hd
  have hc := postRelative43 J cj (preRelative43 J cj old)
  change Relative LinearMap.id (parity g) (J.comp (d.comp J))
  simpa only [LinearMap.id_comp, h₂, hp] using hc

/-- Every insertion site retains its actual Koszul prefix parity for g.
There is no condition on the higher operations or on the number of input letters. -/
theorem nativeLHInsertionConjugate43 (g : A → ℤ) (m : List A → Letters k A) :
    insertionBar g (lhSignedRows43 m) =
      (lhLengthSign43 k A).comp ((insertionBar g m).comp (lhLengthSign43 k A)) := by
  apply Relative.ext (insertion_odd g (lhSignedRows43 m))
    (conjugateOdd43 g _ (insertion_odd g m)) rfl (parity_one g)
  rw [corestrict_insertion]
  apply HHBarMap.ext_word
  intro w
  change taylor (lhSignedRows43 m) (word w) =
    corestrict (lhLengthSign43 k A (insertionBar g m (lhLengthSign43 k A (word w))))
  rw [nativeLHRowConjugate43]
  have h := LinearMap.congr_fun (corestrict_insertion g m) (word w)
  change corestrict (insertionBar g m (word w)) = taylor m (word w) at h
  rw [h, taylor_word, taylor_word]
  cases w with
  | nil => simp
  | cons a w => rfl

/-- Consequently the original whole-map chain equation, in both alphabets and
with all three sets of Taylor coefficients converted, transports without a new hypothesis. -/
theorem nativeLHTransportChain43 (g : A → ℤ) (h : B → ℤ)
    (m : List A → Letters k A) (n : List B → Letters k B) (f : List A → Letters k B)
    (eqn : (insertionBar h n).comp (expand f) = (expand f).comp (insertionBar g m)) :
    (insertionBar h (lhSignedRows43 n)).comp (expand (lhSignedRows43 f)) =
      (expand (lhSignedRows43 f)).comp (insertionBar g (lhSignedRows43 m)) := by
  rw [nativeLHInsertionConjugate43 h n, nativeLHExpandConjugate43 f, nativeLHInsertionConjugate43 g m]
  have sqA (x : Words k A) : lhLengthSign43 k A (lhLengthSign43 k A x) = x :=
    LinearMap.congr_fun (involution43 (k := k) (A := A)) x
  have sqB (x : Words k B) : lhLengthSign43 k B (lhLengthSign43 k B x) = x :=
    LinearMap.congr_fun (involution43 (k := k) (A := B)) x
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, sqA, sqB]
  exact congrArg (lhLengthSign43 k B) (LinearMap.congr_fun eqn (lhLengthSign43 k A x))

#print axioms nativeLHInput_iff_eachFibre43
#print axioms nativeLHRowConjugate43
#print axioms nativeLHExpandConjugate43
#print axioms nativeLHInsertionConjugate43
#print axioms nativeLHTransportChain43

end HigherReconstruction.HHPrimitive.Anchor.Local
end
