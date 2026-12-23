import HigherReconstruction.PaperJoins.Sec031PhysicalCF9OnTruePointedPositiveNorm
import HigherReconstruction.OddRoofPowerDelta
import HigherReconstruction.OddRoofPowerMixed

/-! Actual homogeneous source factors of the published polynomial cofree
coalgebra.  The source allows a bare ξᵤ (log index -1 with η present).
The map cut below lands in the tensor product of the TWO ORIGINAL polynomial
invariant factors, before any scalar read or graph law. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalCuts31
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open PolyComparison.Flow PolyComparison Grid Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
open scoped Classical TensorProduct DirectSum
variable {k I : Type} [Field k] [CharZero k]

def pbwPolynomial (t : Weight.Key I) : Prop := 0 ≤ t.r + Weight.eta t.s

def physicalPart (k I : Type) [Field k] [CharZero k] (n : ℕ) : Submodule k (Inv k I n) :=
  Submodule.span k {z | ∃ X : Fin n → Weight.Key I, (∀ i, pbwPolynomial (X i)) ∧ polarized k X = z}

def normWord {n : ℕ} (X : Fin n → Weight.Key I) (hX : ∀ i, pbwPolynomial (X i)) :
    physicalPart k I n :=
  ⟨polarized k X, Submodule.subset_span ⟨X,hX,rfl⟩⟩

private def forget (k I : Type) [Field k] [CharZero k] (n : ℕ) :
    ↥(physicalPart k I n) →ₗ[k] Grid.Sym.Power.Space k (Weight.Key I) n :=
  (Inv k I n).subtype.comp (physicalPart k I n).subtype

private theorem forget_norm {n : ℕ} (X : Fin n → Weight.Key I) (hX : ∀ i, pbwPolynomial (X i)) :
    forget k I n (normWord X hX) = (polarized k X).val := rfl

/-- Defined on literal ordered tensor basis words. No AddCommGroup instance
on PiTensorProduct and no choice of vector-space complements is needed. -/
private def mask (k I : Type) [Field k] [CharZero k] (n : ℕ)
    (X : Fin n → Weight.Key I) : physicalPart k I n :=
  if h : ∀ i, pbwPolynomial (X i) then (n.factorial:k)⁻¹ • normWord X h else 0

private def splitOff (k I : Type) [Field k] [CharZero k] (n : ℕ) :
    Grid.Sym.Power.Space k (Weight.Key I) n →ₗ[k] ↥(physicalPart k I n) :=
  (Finsupp.linearCombination k (mask k I n)).comp
    (Grid.Sym.Power.coordinates k (Weight.Key I) n).symm.toLinearMap

private theorem split_word {n : ℕ} (X : Fin n → Weight.Key I) :
    splitOff k I n (basisWord k X) = mask k I n X := by
  change Finsupp.linearCombination k (mask k I n)
    ((Grid.Sym.Power.coordinates k (Weight.Key I) n).symm (basisWord k X)) = _
  rw [coordinates_word,Finsupp.linearCombination_single,one_smul]

private theorem split_norm {n : ℕ} (X : Fin n → Weight.Key I) (hX : ∀ i, pbwPolynomial (X i)) :
    splitOff k I n (polarized k X).val = normWord (k:=k) X hX := by
  rw [polarized_sum,map_sum]
  calc
    _ = ∑ _π : Equiv.Perm (Fin n), (n.factorial:k)⁻¹ • normWord (k:=k) X hX := by
      apply Finset.sum_congr rfl
      intro π _
      have hπ : ∀ i, pbwPolynomial ((X ∘ π) i) := fun i => hX (π i)
      have e : normWord (k:=k) X hX = orientation k X π • normWord (k:=k) (X ∘ π) hπ := by
        apply Subtype.ext
        exact polarized_perm k X π
      rw [map_smul,split_word,mask,dif_pos hπ,
        smul_comm (orientation k X π) ((n.factorial:k)⁻¹),← e]
    _ = _ := by
      have hn : (n.factorial:k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul k,smul_smul,mul_inv_cancel₀ hn,one_smul]

/-- The (a,b)-component of deltaS, reduced when a,b>0.  The normalized
Reynolds projection above restricts to the identity on the true physical factors. -/
def cut (k I : Type) [Field k] [CharZero k] (a b : ℕ) :
    ↥(physicalPart k I (a+b)) →ₗ[k] ↥(physicalPart k I a) ⊗[k] ↥(physicalPart k I b) :=
  (TensorProduct.map (splitOff k I a) (splitOff k I b)).comp
    ((delta k (Weight.Key I) a b).comp (forget k I (a+b)))

theorem cut_norm {a b : ℕ} (X : Fin (a+b) → Weight.Key I) (hX : ∀ i, pbwPolynomial (X i)) :
    cut k I a b (normWord X hX) =
      ∑ τ : Cuts a b, orientation k X τ.val •
        (normWord (k:=k) (left (X ∘ τ.val)) (fun _ => hX _) ⊗ₜ[k]
          normWord (k:=k) (right (X ∘ τ.val)) (fun _ => hX _)) := by
  change TensorProduct.map (splitOff k I a) (splitOff k I b)
    (delta k (Weight.Key I) a b (polarized k X).val) = _
  rw [deconcatenate]
  simp only [map_sum,map_smul,TensorProduct.map_tmul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [split_norm (k:=k) (left (X ∘ τ.val)) (fun _ => hX _),
      split_norm (k:=k) (right (X ∘ τ.val)) (fun _ => hX _)]

/-- This is literally deconcatenation on the original tensor, for EVERY
element of the physical factor.  It is not a projection identity assumed
for an arbitrary record, and no ambient complement or HSub instance is used. -/
theorem cut_forget {a b : ℕ} (z : physicalPart k I (a+b)) :
    TensorProduct.map (forget k I a) (forget k I b) (cut k I a b z) =
      delta k (Weight.Key I) a b (forget k I (a+b) z) := by
  let B := (delta k (Weight.Key I) a b).comp (Inv k I (a+b)).subtype
  let H := (TensorProduct.map (forget k I a) (forget k I b)).comp
    ((TensorProduct.map (splitOff k I a) (splitOff k I b)).comp B)
  change H z.val = B z.val
  refine Submodule.span_induction (p := fun v _ => H v = B v) ?_ ?_ ?_ ?_ z.property
  · rintro _ ⟨X,hX,rfl⟩
    change TensorProduct.map (forget k I a) (forget k I b)
      (cut k I a b (normWord X hX)) = delta k (Weight.Key I) a b (polarized k X).val
    rw [cut_norm,deconcatenate]
    simp only [map_sum,map_smul,TensorProduct.map_tmul,forget_norm]
  · change H 0 = B 0
    exact (map_zero H).trans (map_zero B).symm
  · intro x y _ _ hx hy
    change H (x+y) = B (x+y)
    change H x = B x at hx
    change H y = B y at hy
    rw [map_add,map_add,hx,hy]
  · intro c x _ hx
    change H (c • x) = B (c • x)
    change H x = B x at hx
    rw [map_smul,map_smul,hx]

variable [Fintype I] [DecidableEq I]
variable (W : (b m : ℕ) → Top b m → k) (o : Weight.Labels I) (P : Palette k I)

/-- The ACTUAL primitive on this source: the linear map of the installed
literal (9) formula with the SAME W, not a generic cochain row. -/
def primitive (n : ℕ) : ↥(physicalPart k I n) →ₗ[k] Arrays P :=
  (Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) n).comp (physicalPart k I n).subtype

private theorem primitive_norm {n : ℕ} (X : Fin n → Weight.Key I) (hX : ∀ i, pbwPolynomial (X i)) :
    primitive W o P n (normWord X hX) =
      Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) n (polarized k X) := rfl

theorem primitive_read {b : ℕ} (X : Fin (b+1) → Weight.Key I) (hX : ∀ i, pbwPolynomial (X i))
    (w : List (E P)) (y : E P) :
    ((primitive W o P (b+1) (normWord X hX)) w) y = cf9PointedRead31 W o P w y
      (DirectSum.lof k ℕ (fun t => Inv k I (t+1)) b (polarized k X)) := by
  rw [primitive_norm]
  simp only [cf9PointedRead31,DirectSum.toModule_lof,LinearMap.comp_apply]
  rfl

/-- Piece (a,b) of p₂ U = (p₁U ⊗ p₁U) Δ̄S, for a,b positive.  The
formula computes an ACTUAL tensor of whole output cochains, not a scalar
pair test; no Stokes, Q-law or equality of unrelated weights is assumed. -/
theorem primitive_pair {a b : ℕ} (X : Fin (a+b) → Weight.Key I)
    (hX : ∀ i, pbwPolynomial (X i)) :
    TensorProduct.map (primitive W o P a) (primitive W o P b)
      (cut k I a b (normWord X hX)) =
      ∑ τ : Cuts a b, orientation k X τ.val •
        (Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) a (polarized k (left (X ∘ τ.val))) ⊗ₜ[k]
          Grid.Sym.Power.evaluate (cf9PhysicalBasisRows31 W o P) b (polarized k (right (X ∘ τ.val)))) := by
  rw [cut_norm]
  simp only [map_sum,map_smul,TensorProduct.map_tmul,primitive_norm]

#print axioms cut_norm
#print axioms cut_forget
#print axioms primitive_read
#print axioms primitive_pair
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.NativePhysicalCuts31
end
