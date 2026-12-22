import HigherReconstruction.DiagonalKoszulTower

/-!
# Resolution and comparison of the two inverse towers (§2)

For any degreewise finite free cochain complex E over A[[J]], including
unbounded E, the augmentation from the bounded signed Koszul tensor to
the genuine quotient has acyclic kernel. The proof eliminates one
coordinate at a time and uses regularity on the PREVIOUS quotient.
The map from E itself is tracked all the way into the product fiber.
-/

namespace HigherReconstruction.DiagonalTower

noncomputable section
open DiagonalPowerBoxes MvPowerSeries
universe u u' v w

variable {A : Type u} {J : Type u'} [CommRing A] [DecidableEq J]
    (E : Cochain.{max u u',v} (R A J)) (b : Based.{max u u',v,w} E)

include b

/-- A closed element of Kᵣ in the kernel of the actual projection has a
primitive in that same kernel, in every degree. -/
theorem toBox_exact (r : ℕ) (s : List J) (hs : s.Nodup) (n : ℤ)
    (z : (koszul E r s).X (n+1)) (hz : (koszul E r s).d (n+1) z = 0)
    (h0 : aug0 E r (n+1) s z ∈ idealPiece E s.toFinset r (n+1)) :
    ∃ a, (koszul E r s).d n a = z ∧ aug0 E r n s a ∈ idealPiece E s.toFinset r n := by
  induction s generalizing n with
  | nil =>
    have he : (z : E.X (n+1)) ∈ cut A (E.X (n+1)) (∅ : Finset J) r := h0
    rw [cut_empty, Submodule.mem_bot] at he
    exact ⟨0, by rw [map_zero]; exact he.symm, by rw [map_zero]; exact Submodule.zero_mem _⟩
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    have hi' : i ∉ s.toFinset := by simpa using hi
    let f := (X i : R A J)^(r+1)
    let K := koszul E r s
    let x : K.X (n+1) := z.1
    let y : K.X (n+1+1) := z.2
    have hx : K.d (n+1) x + f • y = 0 := congrArg Prod.fst hz
    have hy : K.d (n+1+1) y = 0 := neg_eq_zero.mp (congrArg Prod.snd hz)
    rw [List.toFinset_cons] at h0
    obtain ⟨u, hu⟩ := (cut_insert _ _ _ _).mp h0
    let w : K.X (n+1) := (entry E r s).app (n+1) u
    have hw : aug0 E r (n+1) s (x - f • w) ∈ idealPiece E s.toFinset r (n+1) := by
      rw [map_sub, map_smul, show aug0 E r (n+1) s w = u from aug0_entry E r (n+1) s u]
      exact hu
    have hc : aug0 E r (n+1+1) s (y + K.d (n+1) w) ∈ idealPiece E s.toFinset r (n+1+1) := by
      apply cut_regular (b.basis _) _ _ hi'
      have hd := (idealPiece E s.toFinset r (n+1+1)).add_mem
        (aug0_d E r (n+1) s (x - f • w)) (cut_map (E.d (n+1)) _ _ hw)
      rw [sub_add_cancel] at hd
      have he : K.d (n+1) (x - f • w) = -(f • (y + K.d (n+1) w)) := by
        rw [map_sub, map_smul, eq_neg_of_add_eq_zero_left hx, smul_add, neg_add, sub_eq_add_neg]
      change aug0 E r (n+1+1) s (K.d (n+1) (x - f • w)) ∈ _ at hd
      rw [he, map_neg, map_smul] at hd
      exact (Submodule.neg_mem_iff _).mp hd
    obtain ⟨t, ht, ht0⟩ := ih hs (n+1) (y + K.d (n+1) w)
      (by change K.d _ _ = _; rw [map_add, hy, K.dd, zero_add]) hc
    let c := w - t
    have hd : K.d (n+1) c = -y := by
      change K.d (n+1) (w-t) = _
      rw [map_sub, show K.d (n+1) t = y + K.d (n+1) w from ht, add_comm y, sub_add_cancel_left]
    have he : K.d (n+1) (x - f • c) = 0 := by
      rw [map_sub, map_smul, hd, smul_neg, sub_neg_eq_add, hx]
    have hm : aug0 E r (n+1) s (x - f • c) ∈ idealPiece E s.toFinset r (n+1) := by
      change aug0 E r (n+1) s (x - f • (w-t)) ∈ _
      rw [smul_sub, sub_sub_eq_add_sub, add_sub_right_comm, map_add, map_smul]
      exact Submodule.add_mem _ hw (Submodule.smul_mem _ _ ht0)
    obtain ⟨a, ha, ha0⟩ := ih hs n (x - f • c) he hm
    refine ⟨(a,c), Prod.ext ?_ ?_, ?_⟩
    · change K.d n a + f • c = x
      rw [show K.d n a = x - f • c from ha, sub_add_cancel]
    · change -K.d (n+1) c = y
      rw [hd, neg_neg]
    · rw [List.toFinset_cons]
      exact (cut_insert _ _ _ _).mpr ⟨0, by rw [smul_zero, sub_zero]; exact ha0⟩

theorem toBox_cover (r : ℕ) (s : List J) (hs : s.Nodup) : Cover (toBox E r s) := by
  refine ⟨toBox_surj E r s, ?_⟩
  intro n x hx h0
  obtain ⟨a, ha, ha0⟩ := toBox_exact E b r s hs n x hx
    ((reduce_zero E s.toFinset r _ _).mp h0)
  exact ⟨a, ha, (reduce_zero E s.toFinset r _ _).mpr ha0⟩

theorem KToQ_holim_cover (s : List J) (hs : s.Nodup) :
    Cover (KToQ E s).holim :=
  (KToQ E s).holim_cover (fun r => toBox_cover E b r s hs)

variable [Fintype J]

theorem entries_quasi (s : List J) (hs : s.Nodup) (hall : s.toFinset = Finset.univ) :
    Quasi (entries E s).toHolim := by
  refine Aug.compare (entries E s) (reductions E s.toFinset) (KToQ E s)
    (fun r => toBox_cover E b r s hs) (fun r n x => toBox_entry E r n s x) ?_
  rw [hall]
  exact reductions_quasi E b

/-- All coordinates, in any one fixed order. -/
theorem allEntries_quasi : Quasi (entries E (Finset.univ : Finset J).toList).toHolim :=
  entries_quasi E b _ (Finset.nodup_toList _) (Finset.toList_toFinset _)

#print axioms toBox_exact
#print axioms toBox_cover
#print axioms KToQ_holim_cover
#print axioms allEntries_quasi

end
end HigherReconstruction.DiagonalTower

