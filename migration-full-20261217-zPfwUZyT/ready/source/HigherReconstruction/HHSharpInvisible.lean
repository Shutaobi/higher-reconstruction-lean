import HigherReconstruction.HHSharpHead

/-!
# Every negative bimodule head agrees although infinitely many layers differ.

The discrepancy is at each positive tensor power. t is in the Jacobson
radical and acts invertibly there, so each such cohomology bimodule has
trivial radical head. Nakayama's lemma would forbid this in finite type.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open HigherReconstruction.HHSemi HigherReconstruction.HHPrimitive
universe u
variable (k : Type u) [Field k]
variable (d : ℤ) (hd : 2 ≤ d)

theorem t_surj (i : ℤ) (ne : i ≠ 0) :
    ∀ y : (presents k d hd).Graded i, ∃ x : (presents k d hd).Graded i, t k • x = y := by
  intro y
  by_cases hit : ∃ n, i = wt d n
  · obtain ⟨n,rfl⟩ := hit
    let e := cohomEquiv k d hd n
    obtain ⟨z,hz⟩ := e.surjective y
    obtain ⟨u,hu⟩ := (t_bijective k).surjective z
    exact ⟨e u, (map_smul e (t k) u).symm.trans ((congrArg e hu).trans hz)⟩
  obtain ⟨z,rfl⟩ := cls_surjective (graded k d hd).side i y
  have hz : z.val ∈ (graded k d hd).side.weight i := z.property.1
  rw [Grading.weight_eq] at hz
  have h : z.val = 0 := by
    rcases classify k d i z.val hz with e|⟨e,_⟩|⟨n,_,e,_⟩
    · exact e
    · exact (ne e).elim
    · exact (hit ⟨n,e⟩).elim
  exact ⟨0,(smul_zero _).trans ((map_zero _).symm.trans
    (congrArg (cls (graded k d hd).side i) (Subtype.ext h).symm))⟩

theorem invisible (i : ℤ) (ne : i ≠ 0) :
    SameHead (plain_presents k) (presents k d hd) i :=
  Rad.same_head (plain_presents k) i (presents k d hd) (t k) (parameter_radical k)
    (fun _ => ⟨0,(plain_vanish k i ne).elim _ _⟩) (t_surj k d hd i ne)

theorem distinct (n : ℕ) :
    ¬ SameLayer (plain_presents k) (presents k d hd) (wt d n) :=
  Rad.distinct (plain_presents k) _ (presents k d hd)
    (plain_vanish k _ (wt_ne d hd n)) (cohomEquiv k d hd n).injective.nontrivial

theorem first_invisible :
    SameHead (plain_presents k) (presents k d hd) (1-d) ∧
    ¬ SameLayer (plain_presents k) (presents k d hd) (1-d) := by
  rw [← wt_zero d]
  exact ⟨invisible k d hd _ (wt_ne d hd 0),distinct k d hd 0⟩

end HigherReconstruction.HHSharp.Laurent
