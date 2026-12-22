import HigherReconstruction.D5GeoCechSquare

/-! The sign when contracting the original alternating Čech differential
by insertion of one fixed index. This is the actual deletion-flip
identity of the original sign, with the insertion and erase supports
read literally. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech

variable {m : ℕ}

theorem hr67LocalInsertion_erase_self (s : Finset (Fin m)) (e : Fin m) (he : e ∉ s) :
    (insert e s).erase e = s := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · exact fun ⟨hne, hm⟩ => hm.resolve_left hne
  · intro hj
    exact ⟨fun h => he (h ▸ hj), Or.inr hj⟩

theorem hr67LocalInsertion_erase_other (s : Finset (Fin m)) (e i : Fin m) (h : e ≠ i) :
    (insert e s).erase i = insert e (s.erase i) := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hn, he | hs⟩
    · exact Or.inl he
    · exact Or.inr ⟨hn, hs⟩
  · rintro (he | ⟨hn, hs⟩)
    · subst j
      exact ⟨h, Or.inl rfl⟩
    · exact ⟨hn, Or.inr hs⟩

theorem hr67OriginalCechSign_square (s : Finset (Fin m)) (i : Fin m) :
    sign s i * sign s i = 1 := by
  unfold sign
  rw [← mul_pow, show (-1 : ℤ) * (-1) = 1 by decide, one_pow]

theorem hr67LocalInsertion_sign_exchange (s : Finset (Fin m)) (e i : Fin m)
    (he : e ∉ s) (hi : i ∈ s) :
    sign s i * sign (insert e (s.erase i)) e =
      - (sign (insert e s) e * sign (insert e s) i) := by
  let q := insert e s
  have hne : i ≠ e := fun h => he (h ▸ hi)
  let v : Face q := ⟨e, Finset.mem_insert_self e s⟩
  let w : Face (q.erase e) := ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem hi⟩⟩
  have h := flip_weight q ⟨v,w⟩
  change sign q i * sign (q.erase i) e = -(sign q e * sign (q.erase e) i) at h
  have heq : q.erase e = s := hr67LocalInsertion_erase_self s e he
  have hiq : q.erase i = insert e (s.erase i) := hr67LocalInsertion_erase_other s e i hne.symm
  rw [heq, hiq] at h
  let A := sign q e
  let B := sign s i
  let C := sign q i
  let D := sign (insert e (s.erase i)) e
  have hA : A * A = 1 := hr67OriginalCechSign_square q e
  have hD : D * D = 1 := hr67OriginalCechSign_square _ e
  have h' : A * B = -(C * D) := by
    change A * B = -(C * D)
    have hv : C * D = -(A * B) := h
    rw [hv, neg_neg]
  change B * D = -(A * C)
  calc
    _ = (A * A) * (B * D) := by rw [hA, one_mul]
    _ = (A * D) * (A * B) := by ring
    _ = (A * D) * (-(C * D)) := congrArg (fun z : ℤ => (A * D) * z) h'
    _ = -(A * C) * (D * D) := by ring
    _ = _ := by rw [hD, mul_one]

#print axioms hr67LocalInsertion_sign_exchange
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
