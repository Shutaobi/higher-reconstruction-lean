import HigherReconstruction.HRFormsAtoms
import HigherReconstruction.HRFormsReindex

/-! ## Packs -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 95000
open Grid.Sym

namespace Pieces
variable (z : Fin r → ZeroSeed k I W n) (s : Finset (Fin r))
def splitAt := (Probe.order s).map z

def positions := fun i => (z i).letter.1
def exteriors := fun i => ((z i).a:ℤ)
def factors := fun i => (z i).ω.val

omit [Fintype I] in
theorem positions_zero : positions z + exteriors z = 0 := by
  funext i
  simp [positions,exteriors,Seed.letter]

omit [Fintype I] in
theorem faces :
    part (fun i => (z i).letter) s = base (splitAt z s) := by
  rw [base,splitAt,List.map_map]; rfl

omit [Fintype I] in
theorem ext_pair :
    extD (splitAt z s) + extD (splitAt z sᶜ) = extD (List.ofFn z) := by
  rw [← extD_append,splitAt,splitAt,← take_unshuffle,← drop_unshuffle,List.take_append_drop,
    extD_fn,extD_fn]
  exact Equiv.sum_comp (unshuffle s) (fun i => (z i).a)

omit [Fintype I] in
theorem signs_as_split (C : Degrees → Degrees → ℤ) (hc : ∀ l u, C l u = block (l++u))
    {V : Type} [AddCommGroup V] [Module k V] (b : V) :
    scaled (positions z) (exteriors z) (factors z)
      (Shift.sign (fun i => (z i).letter) s • b) =
    Weight.χ k (C (fe (splitAt z s)) (fe (splitAt z sᶜ))) •
      (b ⊗ₜ[k] (prod (splitAt z s) * prod (splitAt z sᶜ))) := by
  have hsign : Shift.sign (fun i => (z i).letter) s =
      Weight.χ k (inversions (positions z) (unshuffle s)) := by rw [inversion_split]; rfl
  have h0 : inversions (0 : Fin r → ℤ) (unshuffle s) = 0 := by simp [inversions,tick]
  have hforms (i) : Hom (exteriors z i) (factors z i) := (z i).ω.property
  have ht : (profile (positions z ∘ unshuffle s) (exteriors z ∘ unshuffle s)).take s.card =
      fe (splitAt z s) := by
    rw [fe,splitAt,List.map_map,← take_unshuffle]; rfl
  have hb : (profile (positions z ∘ unshuffle s) (exteriors z ∘ unshuffle s)).drop s.card =
      fe (splitAt z sᶜ) := by
    rw [fe,splitAt,List.map_map,← drop_unshuffle]; rfl
  have hf : ((List.ofFn (factors z ∘ unshuffle s)).take s.card).prod = prod (splitAt z s) := by
    rw [prod,splitAt,List.map_map,← take_unshuffle]; rfl
  have hg : ((List.ofFn (factors z ∘ unshuffle s)).drop s.card).prod = prod (splitAt z sᶜ) := by
    rw [prod,splitAt,List.map_map,← drop_unshuffle]; rfl
  rw [hsign,← composed_at C hc _ _ _ hforms]
  dsimp only [composed]
  rw [positions_zero,h0,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul,ht,hb,hf,hg]

def action [CharZero k] (T : Series P W) (u : List (ZeroSeed k I W n)) :=
  Weight.χ k (block (fe u)) •
    (dAt P .even (D (base u)+1) (eval T (base u)) ⊗ₜ[k] prod u)

def out (T : Series P W) (u v : List (ZeroSeed k I W n)) :=
  Weight.χ k (outgoingCross (fe u) (fe v)) •
    (Shift.post T (base u) (base v) ⊗ₜ[k] (prod u * prod v))

def inc (T : Series P W) (o : Weight.Labels I) (u v : List (ZeroSeed k I W n)) :=
  Weight.χ k (incomingCross (fe u) (fe v)) •
    (Shift.pre T o (base u) (base v) ⊗ₜ[k] (prod u * prod v))


#print axioms faces
theorem words_identity [CharZero k] (T : Series P W) (o : Weight.Labels I) (hc : Core T o) :
    action T (List.ofFn z) + (2:k)⁻¹ • ∑ a : Finset (Fin r),
      out T (splitAt z a) (splitAt z aᶜ) =
      ∑ a : Finset (Fin r), inc T o (splitAt z a) (splitAt z aᶜ) := by
  have ha : admissible W (List.ofFn (fun i => (z i).letter)) := by
    have t := base_adm (List.ofFn z)
    rw [base,List.map_ofFn] at t
    exact t
  have q := hc (fun i => (z i).letter) ha
  unfold identityAt at q
  have w := congrArg (scaled (positions z) (exteriors z) (factors z)) q
  simp only [map_add,map_smul,map_sum] at w
  have he (s : Finset (Fin r)) :
      scaled (positions z) (exteriors z) (factors z)
        (Shift.sign (fun i => (z i).letter) s •
          Shift.post T (part (fun i => (z i).letter) s) (part (fun i => (z i).letter) sᶜ)) =
        out T (splitAt z s) (splitAt z sᶜ) := by
    rw [signs_as_split z s outgoingCross outgoing_exact,faces,faces]; rfl
  have hi (s : Finset (Fin r)) :
      scaled (positions z) (exteriors z) (factors z)
        (Shift.sign (fun i => (z i).letter) s •
          Shift.pre T o (part (fun i => (z i).letter) s) (part (fun i => (z i).letter) sᶜ)) =
        inc T o (splitAt z s) (splitAt z sᶜ) := by
    rw [signs_as_split z s incomingCross incoming_exact,faces,faces]; rfl
  have hp : fe (List.ofFn z) = profile (positions z) (exteriors z) := by
    rw [fe,List.map_ofFn]; rfl
  rw [action,hp,block_crossing,base,prod,List.map_ofFn,List.map_ofFn]
  simp only [← he,← hi,map_smul]
  exact w

#print axioms ext_pair
#print axioms signs_as_split
#print axioms words_identity
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
