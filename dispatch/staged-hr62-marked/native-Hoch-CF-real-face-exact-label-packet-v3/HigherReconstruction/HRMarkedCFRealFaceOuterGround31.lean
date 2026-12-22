import HigherReconstruction.DiagonalAngularFaceParametricSelected

/-! Exact consecutive-ground collapse of the original CF Type-(a) face.
The marked merged vertex is inserted at the number of earlier ground
points. The unused ground order is preserved, including an empty block. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

abbrev CFGroundOutside31 (m before c : ℕ) :=
  {j : Fin m // ¬ (before ≤ j.val ∧ j.val < before+c)}

def cfOuterGround31 {m before c : ℕ} (bound : before+c ≤ m)
    (i : Fin (m-c+1)) : Option (CFGroundOutside31 m before c) := by
  have hi := i.isLt
  exact if e : i.val = before then none
    else if q : i.val < before then
      some ⟨⟨i.val, by omega⟩, by change ¬ (before ≤ i.val ∧ i.val < before+c); omega⟩
    else
      some ⟨⟨i.val+c-1, by omega⟩, by change ¬ (before ≤ i.val+c-1 ∧ i.val+c-1 < before+c); omega⟩

theorem cfOuterGround_mark31 {m before c : ℕ} (bound : before+c ≤ m) (i : Fin (m-c+1)) :
    cfOuterGround31 bound i = none ↔ i.val = before := by
  by_cases e : i.val = before
  · simp [cfOuterGround31,e]
  · by_cases q : i.val < before <;> simp [cfOuterGround31,e,q]

theorem cfOuterGround_before31 {m before c : ℕ} (bound : before+c ≤ m) (i : Fin (m-c+1))
    (lo : i.val < before) :
    cfOuterGround31 bound i = some (⟨⟨i.val, by omega⟩, by change ¬ (before ≤ i.val ∧ i.val < before+c); omega⟩ : CFGroundOutside31 m before c) := by
  simp [cfOuterGround31,ne_of_lt lo,lo]

theorem cfOuterGround_after31 {m before c : ℕ} (bound : before+c ≤ m) (i : Fin (m-c+1))
    (hi : before < i.val) :
    cfOuterGround31 bound i =
      some (⟨⟨i.val+c-1, by have _h := i.isLt; omega⟩, by change ¬ (before ≤ i.val+c-1 ∧ i.val+c-1 < before+c); omega⟩ : CFGroundOutside31 m before c) := by
  simp [cfOuterGround31,ne_of_gt hi,not_lt_of_ge (le_of_lt hi)]

theorem cfOuterGround_someValue31 {m before c : ℕ} (bound : before+c ≤ m)
    (i : Fin (m-c+1)) (j : CFGroundOutside31 m before c) (h : cfOuterGround31 bound i = some j) :
    i.val ≠ before ∧ j.val.val = if i.val < before then i.val else i.val+c-1 := by
  have e : i.val ≠ before := by
    intro e
    have p := (cfOuterGround_mark31 bound i).mpr e
    rw [p] at h
    contradiction
  refine ⟨e,?_⟩
  by_cases lo : i.val < before
  · rw [cfOuterGround_before31 bound i lo,Option.some.injEq] at h
    rw [if_pos lo]
    exact (congrArg (fun p : CFGroundOutside31 m before c => p.val.val) h).symm
  · have hi : before < i.val := by omega
    rw [cfOuterGround_after31 bound i hi,Option.some.injEq] at h
    rw [if_neg lo]
    exact (congrArg (fun p : CFGroundOutside31 m before c => p.val.val) h).symm

theorem cfOuterGround_order31 {m before c : ℕ} (bound : before+c ≤ m)
    {i j : Fin (m-c+1)} (ij : i < j) {p q : CFGroundOutside31 m before c}
    (hp : cfOuterGround31 bound i = some p) (hq : cfOuterGround31 bound j = some q) :
    p.val < q.val := by
  have u := cfOuterGround_someValue31 bound i p hp
  have v := cfOuterGround_someValue31 bound j q hq
  have hij : i.val < j.val := ij
  have hne := u.1
  have hnj := v.1
  change p.val.val < q.val.val
  rw [u.2,v.2]
  split_ifs <;> omega

theorem cfOuterGround_bijective31 {m before c : ℕ} (bound : before+c ≤ m) :
    Function.Bijective (cfOuterGround31 bound) := by
  constructor
  · intro i j eq
    generalize h : cfOuterGround31 bound i = v at eq
    cases v with
    | none =>
      have hj : cfOuterGround31 bound j = none := eq.symm
      exact Fin.ext (((cfOuterGround_mark31 bound i).mp h).trans
        ((cfOuterGround_mark31 bound j).mp hj).symm)
    | some p =>
      have hj : cfOuterGround31 bound j = some p := eq.symm
      have vi := cfOuterGround_someValue31 bound i p h
      have vj := cfOuterGround_someValue31 bound j p hj
      have hne := vi.1
      have hnj := vj.1
      apply Fin.ext
      have k := vi.2.symm.trans vj.2
      split_ifs at k <;> omega
  · intro y
    cases y with
    | none =>
      let i : Fin (m-c+1) := ⟨before, by omega⟩
      exact ⟨i, (cfOuterGround_mark31 bound i).mpr rfl⟩
    | some p =>
      have ep := p.val.isLt
      have op := p.property
      by_cases h : p.val.val < before
      · let i : Fin (m-c+1) := ⟨p.val.val, by omega⟩
        refine ⟨i,?_⟩
        rw [cfOuterGround_before31 bound i (show i.val < before from h)]
      · let i : Fin (m-c+1) := ⟨p.val.val+1-c, by omega⟩
        have hi : before < i.val := by dsimp only [i]; omega
        refine ⟨i,?_⟩
        rw [cfOuterGround_after31 bound i hi]
        apply congrArg some
        apply Subtype.ext
        apply Fin.ext
        change (p.val.val+1-c)+c-1 = p.val.val
        omega

def cfOuterGroundEquiv31 {m before c : ℕ} (bound : before+c ≤ m) :
    Fin (m-c+1) ≃ Option (CFGroundOutside31 m before c) :=
  Equiv.ofBijective (cfOuterGround31 bound) (cfOuterGround_bijective31 bound)

#print axioms cfOuterGround_mark31
#print axioms cfOuterGround_someValue31
#print axioms cfOuterGround_order31
#print axioms cfOuterGround_bijective31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
