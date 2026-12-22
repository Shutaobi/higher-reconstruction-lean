import HigherReconstruction.SCMono

/-!
# The three minimal two-loop potentials and their actual weights
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

def odd (k : Type) [Field k] (r : ℕ) : Free k A :=
  mono k [x,x,y] + mono k (List.replicate (2*r+1) y)

def plain (k : Type) [Field k] : Free k A := mono k [x,x,y]

def cubic (k : Type) [Field k] : Free k A :=
  (3:k)⁻¹ • mono k [x,x,x] + mono k [x,y,y,y]

def Weighted (u : Free k J) (w : J → ℕ) (m : ℕ) : Prop :=
  Normal (bouquet J) (bare u) ∧ (∀ j, 0 < w j) ∧ Pure w (bare u) m

theorem odd_weighted (k : Type) [Field k] {r : ℕ} (h : 1 ≤ r) :
    Weighted (odd k r) (weights r 1) (2*r+1) := by
  refine ⟨(minimal_iff _).mpr ?_,positive_weights h (by decide),?_⟩
  · exact (van_mono k (u:=[x,x,y]) (n:=3) (by decide)).add
      (van_mono k (u:=List.replicate (2*r+1) y) (by rw [List.length_replicate];omega))
  · apply add_weight
    · apply mono_weight
      change r+(r+(1+0)) = 2*r+1
      omega
    · apply mono_weight
      rw [weight_y,mul_one]

theorem plain_weighted (k : Type) [Field k] :
    Weighted (plain k) (weights 1 1) 3 :=
  ⟨(minimal_iff _).mpr (van_mono k (u:=[x,x,y]) (by decide)),
    positive_weights (by decide) (by decide),mono_weight k _ (u:=[x,x,y]) rfl⟩

theorem cubic_weighted (k : Type) [Field k] :
    Weighted (cubic k) (weights 3 2) 9 := by
  refine ⟨(minimal_iff _).mpr ?_,positive_weights (by decide) (by decide),?_⟩
  · exact (Substitution.van_smul (3:k)⁻¹ (van_mono k (u:=[x,x,x])
      (n:=3) (by decide))).add (van_mono k (u:=[x,y,y,y]) (by decide))
  · apply add_weight
    · apply scalar_weight
      exact mono_weight k _ (u:=[x,x,x]) rfl
    · exact mono_weight k _ (u:=[x,y,y,y]) rfl

#print axioms odd_weighted
#print axioms plain_weighted
#print axioms cubic_weighted
end HigherReconstruction.PCDual.GZ.Jacobi.Single
