import HigherReconstruction.HRFormsCompleted

/-! Diagonal Taylor evaluation of a constant simplex recovers the actual
chosen Series.star at every finite weight cut. In particular this fixes
the vertex normalization, including the 1/r! and the arity-one row. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Finset
open scoped TensorProduct
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W : ℕ}
variable (T : Series P W) (x : Weight.Pos k I W 1)

def zeros (r : ℕ) : Fin r → ℤ := fun _ => 0
theorem zeros_sum (j : ℕ) : (∑ i, zeros (j+1) i)+1 = 1 := by simp [zeros]
def unitForm (k : Type) [Field k] (n : ℕ) : piece k n 0 :=
  ⟨1,by simpa using Hom.scalar (n:=n) (1:k)⟩

def identify (P : Palette k I) (W m : ℕ) {p q : ℤ} (e : p=q) :
    Trunc P .even (W:ℤ) p m →ₗ[k] Trunc P .even (W:ℤ) q m :=
  by subst q; exact LinearMap.id

theorem identify_at (P : Palette k I) (W m : ℕ) {p q : ℤ} (e : p=q)
    (a : Pos P .even (W:ℤ) p) (b : Pos P .even (W:ℤ) q) (ha : a.val=b.val) :
    identify P W m e ((layer P .even (W:ℤ) p m).mkQ a) =
      (layer P .even (W:ℤ) q m).mkQ b := by
  subst q
  cases (Subtype.ext ha : a = b)
  rfl

def constantRow (j : ℕ) : Pos P .even (W:ℤ) 1 :=
  ⟨eval T (List.replicate (j+1) (0,x.val)), by
    have t : eval T (List.ofFn (fun _ : Fin (j+1) => (0,x.val))) ∈
        Pos P .even (W:ℤ) ((∑ i, zeros (j+1) i)+1) :=
      (positive T (zeros (j+1)) (Nat.succ_pos j) (fun _ => x)).property
    rw [zeros_sum,List.ofFn_const] at t
    exact t⟩

def constantAt (j m n : ℕ) : Trunc P .even (W:ℤ) 1 m ⊗[k] Forms k n :=
  let u := zeros (j+1)
  let F := coded T u (Nat.succ_pos j)
  (identify P W m (zeros_sum j)).rTensor (Forms k n)
    ((F.complete u u n (fun i => (F.source i).pureSection
      (fun b => Weight.window k I W (u i+1) b x) (fun _ _ _ => rfl) (unitForm k n))).val m)

theorem constantAt_eq (j m n : ℕ) :
    constantAt T x j m n =
      (layer P .even (W:ℤ) 1 m).mkQ (constantRow T x j) ⊗ₜ[k] (1 : Forms k n) := by
  have hc₀ := completed_pure T (zeros (j+1)) (zeros (j+1)) (Nat.succ_pos j)
    (fun _ => x) (fun _ => unitForm k n) m
  dsimp only [constantAt]
  rw [hc₀,HRForms.atom]
  have hc : crossing (zeros (j+1)) (zeros (j+1)) = 0 := by simp [crossing,zeros]
  have ho : (List.ofFn (fun _ : Fin (j+1) => (unitForm k n).val)).prod = 1 := by
    simp [unitForm,List.ofFn_const]
  rw [hc,ho,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul,LinearMap.rTensor_tmul]
  apply congrArg (fun z : Trunc P .even (W:ℤ) 1 m => z ⊗ₜ[k] (1 : Forms k n))
  apply identify_at P W m (zeros_sum j)
    (positive T (zeros (j+1)) (Nat.succ_pos j) (fun _ => x)) (constantRow T x j)
  change eval T (List.ofFn (fun _ : Fin (j+1) => (0,x.val))) =
    eval T (List.replicate (j+1) (0,x.val))
  rw [List.ofFn_const]

variable [CharZero k]

def vertexValue : Pos P .even (W:ℤ) 1 := ⟨T.star x.val,T.star_positive x.property⟩

theorem diagonal (m n : ℕ) :
    (∑ j ∈ range m, ((Nat.factorial (j+1):k)⁻¹) • constantAt T x j m n) =
      (layer P .even (W:ℤ) 1 m).mkQ (vertexValue T x) ⊗ₜ[k] (1 : Forms k n) := by
  let a := ∑ j ∈ range m, ((Nat.factorial (j+1):k)⁻¹) • constantRow T x j
  have he : (layer P .even (W:ℤ) 1 m).mkQ (vertexValue T x) =
      (layer P .even (W:ℤ) 1 m).mkQ a := by
    apply (Submodule.Quotient.eq _).mpr
    change T.star x.val - a.val ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 1
    have eq : a.val = ∑ j ∈ range m, summand T x.val j := by
      change (Pos P .even (W:ℤ) 1).subtype a = _
      simp only [a,map_sum,map_smul]
      rfl
    rw [eq]
    exact (evaluation_iff T x.property _).mpr rfl m
  rw [he]
  simp only [constantAt_eq,a,map_sum,map_smul,TensorProduct.sum_tmul,TensorProduct.smul_tmul']

#print axioms identify_at
#print axioms constantAt_eq
#print axioms diagonal
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
