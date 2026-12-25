import HigherReconstruction.JetImages

namespace HigherReconstruction.JetImages

open Set TopologicalSpace

/-- Actual inverse system of groups, with each given transporter literally a
coset of its given closed subgroup. The only geometry-specific hypothesis is
Chevalley's open-piece consequence for actual subgroup images under the
given homomorphisms. The image-of-coset formula is a proof, not a callback. -/
theorem compatible_actual_cosets_of_chevalley32
    {G : ℕ → Type*} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    [∀ n, NoetherianSpace (G n)]
    (f : ∀ m n, n ≤ m → G m →* G n)
    (compose : ∀ m r n (hrm : r ≤ m) (hnr : n ≤ r) (x : G m),
      f r n hnr (f m r hrm x) = f m n (hnr.trans hrm) x)
    (H : ∀ n, Subgroup (G n)) (a : ∀ n, G n)
    (closedH : ∀ n, IsClosed (H n : Set (G n)))
    (preserve : ∀ m n (h : n ≤ m) (x : G m),
      x ∈ (fun z : G m => a m * z) '' (H m : Set (G m)) →
      f m n h x ∈ (fun z : G n => a n * z) '' (H n : Set (G n)))
    (lc : ∀ n (a : G n), Continuous fun x : G n => a * x)
    (rc : ∀ n (a : G n), Continuous fun x : G n => x * a)
    (ic : ∀ n, Continuous fun x : G n => x⁻¹)
    (chevalley : ∀ m n (h : n ≤ m),
      IsClosed (H m : Set (G m)) →
      ∃ U : Set (G n), IsOpen U ∧
        (U ∩ closure ((H m).map (f m n h) : Set (G n))).Nonempty ∧
        U ∩ closure ((H m).map (f m n h) : Set (G n)) ⊆
          ((H m).map (f m n h) : Set (G n))) :
    ∃ x : ∀ n, G n,
      (∀ n, x n ∈ (fun z : G n => a n * z) '' (H n : Set (G n))) ∧
      ∀ n, f (n+1) n (Nat.le_succ n) (x (n+1)) = x n := by
  let T : ℕ → Type _ := fun n =>
    {x : G n // x ∈ (fun z : G n => a n * z) '' (H n : Set (G n))}
  let pr : ∀ m n, n ≤ m → T m → T n := fun m n h x =>
    ⟨f m n h x.val, preserve m n h x.val x.property⟩
  have hcomp : ∀ m r n (hrm : r ≤ m) (hnr : n ≤ r) (x : T m),
      pr r n hnr (pr m r hrm x) = pr m n (hnr.trans hrm) x := by
    intro m r n hrm hnr x
    apply Subtype.ext
    exact compose m r n hrm hnr x.val
  have pts : ∀ n, Nonempty (T n) := by
    intro n
    exact ⟨⟨a n * 1, 1, (H n).one_mem, rfl⟩⟩
  obtain ⟨p,hp⟩ := compatible_jets_of_coset_pieces
    (G := G) (T := T) pr hcomp pts
    (fun n (x : T n) => x.val) (fun _ => continuous_subtype_val)
    lc rc ic (by
      intro m n h
      obtain ⟨U,ho,hn,hs⟩ := chevalley m n h (closedH m)
      refine ⟨(H m).map (f m n h), f m n h (a m), U, ho, hn, hs, ?_⟩
      ext x
      change (∃ y : T m, pr m n h y = x) ↔
        x.val ∈ (fun z : G n => f m n h (a m) * z) ''
          ((H m).map (f m n h) : Set (G n))
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨z,hz,hzy⟩ := y.property
        refine ⟨f m n h z, ⟨z,hz,rfl⟩, ?_⟩
        have he : f m n h y.val = x.val := congrArg (fun q : T n => q.val) hy
        calc
          f m n h (a m) * f m n h z = f m n h (a m * z) := (map_mul _ _ _).symm
          _ = f m n h y.val := congrArg _ hzy
          _ = x.val := he
      · rintro ⟨z,⟨w,hw,rfl⟩,hz⟩
        let y : T m := ⟨a m * w, w, hw, rfl⟩
        refine ⟨y, ?_⟩
        apply Subtype.ext
        change f m n h (a m * w) = x.val
        rw [map_mul]
        exact hz)
  refine ⟨fun n => (p n).val, fun n => (p n).property, ?_⟩
  intro n
  exact congrArg (fun q : T n => q.val) (hp n)

end HigherReconstruction.JetImages
#print axioms HigherReconstruction.JetImages.compatible_actual_cosets_of_chevalley32
