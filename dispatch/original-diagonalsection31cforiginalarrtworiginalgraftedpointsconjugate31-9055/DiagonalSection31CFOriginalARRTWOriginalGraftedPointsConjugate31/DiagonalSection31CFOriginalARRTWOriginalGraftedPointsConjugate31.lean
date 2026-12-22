import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafPathConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalGraftedPointsInjective31
import Mathlib.Tactic.Ring

/-! Under the *real* mirrored chart parameters the true entire original
graft is equivariant, not just one final leaf vector. The lower factor
uses the original conjugate copy and the same scale at each node.
Ground heights therefore vanish exactly; positivity of upper targets
and real horizontal order are separate open conditions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWGraftPath_conjugate31 (L : List CF31MagnifyingStep) (z : ℝ × ℝ) :
    cf31GraftPath (L.map (fun s => (bar s.1,s.2))) (bar z) = bar (cf31GraftPath L z) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons,cf31GraftPath,ih]
    apply Prod.ext
    · rfl
    · change -s.1.2+s.2*(-(cf31GraftPath L z).2) =
        -(s.1.2+s.2*(cf31GraftPath L z).2)
      ring

theorem cf31ARRTWOriginalGraftedPoints_conjugate31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (invariant : ∀ S, S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding ∈ F ↔ S ∈ F)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n) (y : Chart ℝ b n)
    (mirror : ∀ S ∈ F,
      (a (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding)).1 y = bar ((a S).1 y) ∧
      (a (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding)).2 y = (a S).2 y)
    (i : CFDoubleLabels31 b n) :
    cf31ARRTWOriginalGraftedPoints31 F a y (cf31ARRTWDoubledConjugate31 b n i) =
      bar (cf31ARRTWOriginalGraftedPoints31 F a y i) := by
  let m (S : Finset (CFDoubleLabels31 b n)) := S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  let G (S : Finset (CFDoubleLabels31 b n)) : CF31MagnifyingStep := ((a S).1 y,(a S).2 y)
  let q (s : CF31MagnifyingStep) : CF31MagnifyingStep := (bar s.1,s.2)
  let L := cf31ARRTWOriginalLeafPath31 F i
  have sub : (cf31ARRTWOriginalLeafPath31 F (cf31ARRTWDoubledConjugate31 b n i)).map G =
      (L.map G).map q := by
    rw [cf31ARRTWOriginalLeafPath_conjugate31 F invariant laminar i]
    change (L.map m).map G = (L.map G).map q
    simp only [List.map_map]
    apply List.map_congr_left
    intro S hS
    have hs := mirror S ((cf31ARRTWOriginalLeafPath_mem31 F i S).mp hS).1
    exact Prod.ext hs.1 hs.2
  unfold cf31ARRTWOriginalGraftedPoints31 cf31ARRTWGraftTailValue31
  simp only [List.map_map]
  calc
    _ = cf31GraftPath ((L.map G).map q) 0 := by
      have h := congrArg (fun steps => cf31GraftPath steps (0 : ℝ × ℝ)) sub
      simpa only [List.map_map] using h
    _ = _ := by
      have h0 : (bar (0 : ℝ × ℝ)) = 0 := by
        apply Prod.ext
        · rfl
        · exact neg_zero
      have h := cf31ARRTWGraftPath_conjugate31 (L.map G) (0 : ℝ × ℝ)
      rw [h0] at h
      simpa only [List.map_map] using h

theorem cf31ARRTWOriginalGraftedPoints_groundHeight31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n) (y : Chart ℝ b n)
    (h : ∀ i, cf31ARRTWOriginalGraftedPoints31 F a y (cf31ARRTWDoubledConjugate31 b n i) =
      bar (cf31ARRTWOriginalGraftedPoints31 F a y i)) (j : Fin n) :
    (cf31ARRTWOriginalGraftedPoints31 F a y (.inr (.inr j))).2 = 0 := by
  have e := congrArg Prod.snd (h (.inr (.inr j)))
  let z := cf31ARRTWOriginalGraftedPoints31 F a y (.inr (.inr j))
  change z.2 = -(z.2) at e
  have h2 : (2 : ℝ) * z.2 = 0 := by
    calc
      _ = z.2+z.2 := two_mul _
      _ = -z.2+z.2 := congrArg (fun t : ℝ => t+z.2) e
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

#print axioms cf31ARRTWGraftPath_conjugate31
#print axioms cf31ARRTWOriginalGraftedPoints_conjugate31
#print axioms cf31ARRTWOriginalGraftedPoints_groundHeight31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
