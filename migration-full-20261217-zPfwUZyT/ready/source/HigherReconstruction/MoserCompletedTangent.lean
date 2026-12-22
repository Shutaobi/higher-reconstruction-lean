import HigherReconstruction.MoserJetDerivation
import HigherReconstruction.MoserJetDerivativeCut

/-!
The image of the actual completed augmentation–Jacobian product in the
finite cyclic quotient. Passing from a closed ideal to its algebraic
approximants is justified before reducing, not silently assumed.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit
open Finset Matrix Set

variable {k X : Type*} [Field k] [Fintype X] [DecidableEq X]

def wOne : X → ℕ := fun _ => 1

def jetLog (n : ℕ) (P : WordSeries k X) : CyclicJet k X n := cyclicProj k X n (trunc n P)

def cutPotential (n : ℕ) (W : WordSeries k X) : Poly k X := flatten (trunc (n+1) W)

abbrev wideIdeal (W : WordSeries k X) := nI wOne (jac wOne W.val)

def cyclicImage (n : ℕ) (I : Submodule k (Series k X)) : Set (CyclicJet k X n) :=
  {z | ∃ P : WordSeries k X, P.val ∈ I ∧ jetLog n P = z}

def sandwichJet (n : ℕ) (W : WordSeries k X) : Submodule k (CyclicJet k X n) :=
  Submodule.map (polyCycJet k X n) (Submodule.span k (cyclicSandwich (cutPotential n W)))

omit [Fintype X] [DecidableEq X] in
theorem flatten_aug (n : ℕ) (A : WordSeries k X) (ha : A.val 0 = 0) :
    flatten (trunc n A) [] = 0 := by
  by_cases hn : 0 < n
  · change (∑ d : Fin n, (trunc n A).val d) [] = 0
    change Finsupp.lapply (R := k) ([] : List X) (∑ d : Fin n, (trunc n A).val d) = 0
    rw [map_sum]
    let z : Fin n := ⟨0,hn⟩
    rw [Finset.sum_eq_single z]
    · change A.val 0 [] = 0
      simp [ha]
    · intro b _ hb
      change A.val b.val [] = 0
      exact homogeneous_support (A.property b.val) (by
        intro he
        apply hb
        apply Fin.ext
        exact he.symm)
    · simp
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [flatten]

omit [Fintype X] in
/-- Truncated completed products of the positive direction, two outer
factors and the actual derivative are represented by the same polynomial
sandwich in the rank chart. -/
theorem actual_sandwich_jet (n : ℕ) (W A B C : WordSeries k X)
    (ha : A.val 0 = 0) (i : X) :
    jetLog n (fMul A (fMul (fMul B (completedDeriv i W)) C)) ∈ sandwichJet n W := by
  let a : augmented k X := ⟨flatten (trunc n A),flatten_aug n A ha⟩
  let b : Poly k X := flatten (trunc n B)
  let c : Poly k X := flatten (trunc n C)
  let p : Poly k X := cutPotential n W
  let u : Poly k X := cat k X (cat k X (cat k X a.val b) (deriv k i p)) c
  have r : trace k X u ∈ Submodule.span k (cyclicSandwich p) :=
    Submodule.subset_span ⟨i,a,b,c,rfl⟩
  change ∃ v ∈ Submodule.span k (cyclicSandwich p),
    polyCycJet k X n v = cyclicProj k X n (trunc n (fMul A (fMul (fMul B (completedDeriv i W)) C)))
  refine ⟨trace k X u,r,?_⟩
  rw [polyCycJet_trace, trunc_mul, trunc_mul, trunc_mul]
  have h : polyJet n u =
      jMul (jMul (jMul (trunc n A) (trunc n B)) (trunc n (completedDeriv i W))) (trunc n C) := by
    change polyJet n (cat k X (cat k X (cat k X (flatten (trunc n A)) (flatten (trunc n B)))
      (deriv k i (flatten (trunc (n+1) W)))) (flatten (trunc n C))) = _
    rw [polyJet_cat,polyJet_cat,polyJet_cat,polyJet_flat,polyJet_flat,polyJet_flat,polyJet_deriv_flat]
  rw [h, ← jMul_assoc, ← jMul_assoc]

omit [Fintype X] in
/-- The uncompleted algebraic span of sandwiches is enough for the
closed ideal after applying a finite cyclic cut. -/
theorem algebraic_sandwich_jet (n : ℕ) (W A : WordSeries k X)
    (ha : A.val 0 = 0) {P : Series k X} (hp : P ∈ algebraicJac wOne W.val) :
    ∀ hP : Graded wOne P, jetLog n (fMul A ⟨P,hP⟩) ∈ sandwichJet n W := by
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨i,b,c,hb,hc,rfl⟩ := hp
    intro hP
    exact actual_sandwich_jet n W A ⟨b,hb⟩ ⟨c,hc⟩ ha i
  | zero =>
    intro _
    change cyclicProj k X n (trunc n (fMul A ⟨0,_⟩)) ∈ sandwichJet n W
    have h : fMul A ⟨0,fun _ => Submodule.zero_mem _⟩ = ⟨0,fun _ => Submodule.zero_mem _⟩ := by
      apply Subtype.ext
      funext d
      simp [fMul]
    rw [h]
    change cyclicProj k X n (0 : JetVec k X n) ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | add P Q _ _ ihP ihQ =>
    intro h
    have hp : Graded wOne P := (algebraicJac_twoSided W.property).graded _ (by assumption)
    have hq : Graded wOne Q := (algebraicJac_twoSided W.property).graded _ (by assumption)
    have he : fMul A ⟨P+Q,h⟩ = fAdd (fMul A ⟨P,hp⟩) (fMul A ⟨Q,hq⟩) :=
      f_left_distrib A ⟨P,hp⟩ ⟨Q,hq⟩
    change cyclicProj k X n (trunc n (fMul A ⟨P+Q,h⟩)) ∈ _
    rw [he, trunc_add]
    have hm (L M : JetVec k X n) : cyclicProj k X n (jAdd L M) =
        cyclicProj k X n L + cyclicProj k X n M := (cyclicProj k X n).map_add L M
    rw [hm]
    exact Submodule.add_mem _ (ihP hp) (ihQ hq)
  | smul a P _ ihP =>
    intro h
    have hp : Graded wOne P := (algebraicJac_twoSided W.property).graded _ (by assumption)
    have he : fMul A ⟨a • P,h⟩ = fScale a (fMul A ⟨P,hp⟩) := by
      apply Subtype.ext
      funext d
      simp only [fMul, fScale, times, Pi.smul_apply, map_smul, Finset.smul_sum]
    change cyclicProj k X n (trunc n (fMul A ⟨a • P,h⟩)) ∈ _
    rw [he, trunc_scale]
    have hm (L : JetVec k X n) : cyclicProj k X n (jScale a L) =
        a • cyclicProj k X n L := (cyclicProj k X n).map_smul a L
    rw [hm]
    exact Submodule.smul_mem _ _ (ihP hp)

def cyclicImageSubmodule (n : ℕ) (I : Submodule k (Series k X)) :
    Submodule k (CyclicJet k X n) where
  carrier := cyclicImage n I
  zero_mem' := by
    refine ⟨⟨0,fun _ => Submodule.zero_mem _⟩, I.zero_mem,?_⟩
    exact (cyclicProj k X n).map_zero
  add_mem' := by
    rintro x y ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩
    refine ⟨fAdd P Q,I.add_mem hP hQ,?_⟩
    change cyclicProj k X n (trunc n (fAdd P Q)) = _
    rw [trunc_add]
    have hm (L M : JetVec k X n) : cyclicProj k X n (jAdd L M) =
        cyclicProj k X n L + cyclicProj k X n M := (cyclicProj k X n).map_add L M
    exact hm _ _
  smul_mem' := by
    rintro a x ⟨P,hP,rfl⟩
    refine ⟨fScale a P,I.smul_mem a hP,?_⟩
    change cyclicProj k X n (trunc n (fScale a P)) = _
    rw [trunc_scale]
    have hm (L : JetVec k X n) : cyclicProj k X n (jScale a L) =
        a • cyclicProj k X n L := (cyclicProj k X n).map_smul a L
    exact hm _

omit [Fintype X] in
theorem algebraic_ni_jet (n : ℕ) (W : WordSeries k X) {P : Series k X}
    (hp : P ∈ nI wOne (algebraicJac wOne W.val)) :
    ∀ hP : Graded wOne P, jetLog n ⟨P,hP⟩ ∈ sandwichJet n W := by
  let I := algebraicJac wOne W.val
  have hI := (algebraicJac_twoSided W.property).graded
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨a,b,ha,ha0,hb,rfl⟩ := hp
    intro hab
    exact algebraic_sandwich_jet n W ⟨a,ha⟩ ha0 hb (hI b hb)
  | zero =>
    intro _
    change cyclicProj k X n (0 : JetVec k X n) ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | add P Q hP hQ ihP ihQ =>
    intro h
    have hp : Graded wOne P := nI_graded hI hP
    have hq : Graded wOne Q := nI_graded hI hQ
    change cyclicProj k X n (trunc n (fAdd ⟨P,hp⟩ ⟨Q,hq⟩)) ∈ _
    rw [trunc_add]
    have hm (L M : JetVec k X n) : cyclicProj k X n (jAdd L M) =
        cyclicProj k X n L + cyclicProj k X n M := (cyclicProj k X n).map_add L M
    rw [hm]
    exact Submodule.add_mem _ (ihP hp) (ihQ hq)
  | smul a P hP ihP =>
    intro _
    have hp : Graded wOne P := nI_graded hI hP
    change cyclicProj k X n (trunc n (fScale a ⟨P,hp⟩)) ∈ _
    rw [trunc_scale]
    have hm (L : JetVec k X n) : cyclicProj k X n (jScale a L) =
        a • cyclicProj k X n L := (cyclicProj k X n).map_smul a L
    rw [hm]
    exact Submodule.smul_mem _ _ (ihP hp)

theorem completed_image_le (n : ℕ) (W : WordSeries k X) :
    cyclicImageSubmodule n (wideIdeal W) ≤ sandwichJet n W := by
  rintro _ ⟨P,hP,rfl⟩
  obtain ⟨Q, hQ, eq⟩ := ni_jac_trunc_lift (by intro i; exact Nat.zero_lt_succ 0)
    W.property hP n
  have hQ' : Graded wOne Q := nI_graded (algebraicJac_twoSided W.property).graded hQ
  have e : trunc n ⟨Q,hQ'⟩ = trunc n P := Subtype.ext (funext fun d => eq d d.isLt)
  change cyclicProj k X n (trunc n P) ∈ _
  rw [← e]
  exact algebraic_ni_jet n W hQ hQ'

def wordSeriesOf (p : Poly k X) : WordSeries k X := evalValue (letter k) p

omit [Fintype X] [DecidableEq X] in
theorem wordSeriesOf_aug {p : Poly k X} (hp : p [] = 0) :
    (wordSeriesOf p).val 0 = 0 := by
  apply Finsupp.ext
  intro u
  change evalPoly (letter k) p 0 u = 0
  rw [evalPoly_letters, select_length_coeff]
  cases u with
  | nil => simp [hp]
  | cons x u => simp

omit [Fintype X] in
theorem sandwichJet_le_completed (n : ℕ) (W : WordSeries k X) :
    sandwichJet n W ≤ cyclicImageSubmodule n (wideIdeal W) := by
  unfold sandwichJet
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,a,b,c,rfl⟩
  let A := wordSeriesOf a.val
  let B := wordSeriesOf b
  let C := wordSeriesOf c
  let P := fMul A (fMul (fMul B (completedDeriv i W)) C)
  have ha : A.val 0 = 0 := wordSeriesOf_aug a.property
  have hJ := jac_closed wOne W.val
  have hb : (fMul (fMul B (completedDeriv i W)) C).val ∈ jac wOne W.val :=
    hJ.right _ _ (hJ.left _ _ B.property (jac_contains W.property i)) C.property
  have hP : P.val ∈ wideIdeal W :=
    Submodule.subset_span ⟨A.val,_, A.property, ha,hb,rfl⟩
  refine ⟨P,hP,?_⟩
  change cyclicProj k X n (trunc n P) =
    polyCycJet k X n (trace k X
      (cat k X (cat k X (cat k X a.val b) (deriv k i (cutPotential n W))) c))
  rw [polyCycJet_trace, polyJet_cat, polyJet_cat, polyJet_cat]
  change cyclicProj k X n (trunc n (fMul A (fMul (fMul B (completedDeriv i W)) C))) = _
  rw [trunc_mul, trunc_mul, trunc_mul, cutPotential, polyJet_deriv_flat]
  change cyclicProj k X n (jMul (polyJet n a.val)
      (jMul (jMul (polyJet n b) (trunc n (completedDeriv i W))) (polyJet n c))) = _
  rw [← jMul_assoc, ← jMul_assoc]

theorem completed_tangent_image (n : ℕ) (W : WordSeries k X) :
    cyclicImageSubmodule n (wideIdeal W) = sandwichJet n W :=
  le_antisymm (completed_image_le n W) (sandwichJet_le_completed n W)

theorem actual_tangent_completed (n : ℕ) (W : WordSeries k X) :
    Set.range (fun D : AugJetDerivation k X n =>
      cyclicProj k X n (D.toLin (polyJetLin k X n (cutPotential n W)))) =
    cyclicImage n (wideIdeal W) := by
  rw [actual_tangent_jet]
  change (↑(sandwichJet n W) : Set (CyclicJet k X n)) = ↑(cyclicImageSubmodule n (wideIdeal W))
  rw [completed_tangent_image]

#print axioms flatten_aug
#print axioms actual_sandwich_jet
#print axioms algebraic_sandwich_jet
#print axioms completed_tangent_image
#print axioms actual_tangent_completed

end HigherReconstruction.Moser.InverseLimit
