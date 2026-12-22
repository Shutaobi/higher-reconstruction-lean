import HigherReconstruction.Spine
import Mathlib.Topology.NoetherianSpace
import Mathlib.Algebra.Group.Subgroup.Basic

/-! The stabilization part of manuscript Lemma 3.2 / Corollary 7.1.
Only translations are assumed continuous, not multiplication with respect to
the ordinary product topology. This is important for the Zariski application. -/
namespace HigherReconstruction.JetImages

open Set TopologicalSpace

section Group
variable {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G)
  (left : ∀ g : G, Continuous fun x : G => g * x)
  (right : ∀ g : G, Continuous fun x : G => x * g)
  (inv : Continuous fun x : G => x⁻¹)
include left right in

theorem closure_mul {x y : G} (hx : x ∈ closure (H : Set G))
    (hy : y ∈ closure (H : Set G)) : x * y ∈ closure (H : Set G) := by
  apply closure_minimal (t := (fun a : G => a * y) ⁻¹' closure (H : Set G)) _
    (isClosed_closure.preimage (right y)) hx
  intro a ha
  exact closure_minimal
    (t := (fun b : G => a * b) ⁻¹' closure (H : Set G))
    (fun b hb => subset_closure (H.mul_mem ha hb))
    (isClosed_closure.preimage (left a)) hy

include inv in
theorem closure_inv {x : G} (hx : x ∈ closure (H : Set G)) :
    x⁻¹ ∈ closure (H : Set G) :=
  closure_minimal
    (t := (fun a : G => a⁻¹) ⁻¹' closure (H : Set G))
    (fun _ ha => subset_closure (H.inv_mem ha)) (isClosed_closure.preimage inv) hx

include left right inv in
/-- A nonempty relatively open portion of the closure contained in H
forces H itself to be closed. No closed-image fact is assumed. -/
theorem closed_of_open_piece {U : Set G} (openU : IsOpen U)
    (hit : (U ∩ closure (H : Set G)).Nonempty)
    (inside : U ∩ closure (H : Set G) ⊆ (H : Set G)) :
    IsClosed (H : Set G) := by
  refine isClosed_of_closure_subset ?_
  intro x hx
  rcases hit with ⟨u, hu, huc⟩
  have hxu := closure_mul H left right hx huc
  have hmem : x * u ∈ (fun z : G => x⁻¹ * z) ⁻¹' U := by
    change x⁻¹ * (x * u) ∈ U
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hu
  obtain ⟨y, hy, hyH⟩ :=
    mem_closure_iff.mp hxu _ (openU.preimage (left x⁻¹)) hmem
  have hxy := closure_mul H left right (closure_inv H inv hx) (subset_closure hyH)
  have hxyH : x⁻¹ * y ∈ H := inside ⟨hy, hxy⟩
  have hh : y * (x⁻¹ * y)⁻¹ ∈ H := H.mul_mem hyH (H.inv_mem hxyH)
  have he : y * (x⁻¹ * y)⁻¹ = x := by rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  exact he ▸ hh

include left in
theorem coset_closed (closedH : IsClosed (H : Set G)) (a : G) :
    IsClosed ((fun x : G => a * x) '' (H : Set G)) := by
  have he : (fun x : G => a * x) '' (H : Set G) =
      (fun x : G => a⁻¹ * x) ⁻¹' (H : Set G) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change a⁻¹ * (a * z) ∈ H
      simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hz
    · intro hx
      refine ⟨a⁻¹ * x, hx, ?_⟩
      simp only [← mul_assoc, mul_inv_cancel, one_mul]
  rw [he]
  exact closedH.preimage (left a⁻¹)

end Group

theorem antitone_closed_eventual {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (C : ℕ → Closeds X) (hC : Antitone C) :
    ∃ n, ∀ m, n ≤ m → C m = C n := by
  let hW : WellFoundedLT (Closeds X) :=
    ((noetherianSpace_TFAE X).out 0 1).mp (show NoetherianSpace X from inferInstance)
  obtain ⟨p, ⟨n, rfl⟩, hp⟩ := hW.wf.has_min (range C) ⟨C 0, ⟨0, rfl⟩⟩
  refine ⟨n, fun m hm => ?_⟩
  by_contra hn
  exact hp (C m) ⟨m, rfl⟩ (lt_of_le_of_ne (hC hm) hn)

section Jets
variable {T : ℕ → Type*} [∀ n, TopologicalSpace (T n)] [∀ n, NoetherianSpace (T n)]
  (proj : ∀ m n, n ≤ m → T m → T n)
  (compose : ∀ m r n (hrm : r ≤ m) (hnr : n ≤ r) (x : T m),
    proj r n hnr (proj m r hrm x) = proj m n (hnr.trans hrm) x)
  (closedRange : ∀ m n (h : n ≤ m), IsClosed (range (proj m n h)))

include compose closedRange in
theorem stable_images_of_closed : Spine.StableImages proj := by
  intro n
  let C := fun q : ℕ => (⟨range (proj (n + q) n (Nat.le_add_right n q)),
    closedRange (n+q) n (Nat.le_add_right n q)⟩ : Closeds (T n))
  have hC : Antitone C := by
    intro q r hqr
    change range (proj (n + r) n _) ⊆ range (proj (n + q) n _)
    rintro y ⟨x, rfl⟩
    have h := Nat.add_le_add_left hqr n
    exact ⟨proj (n+r) (n+q) h x, compose (n+r) (n+q) n h (Nat.le_add_right n q) x⟩
  obtain ⟨q, hq⟩ := antitone_closed_eventual C hC
  refine ⟨n+q, Nat.le_add_right n q, ?_⟩
  intro m hm
  have mn : n ≤ m := (Nat.le_add_right n q).trans hm
  have he : n + (m-n) = m := Nat.add_sub_of_le mn
  have hqm : q ≤ m-n := by omega
  have hh := congrArg (fun S : Closeds (T n) => (S : Set (T n))) (hq (m-n) hqm)
  simp only [C] at hh
  convert hh using 1
  change range (proj m n _) = range (proj (n + (m - n)) n _)
  have hc {r s : ℕ} (eq : r = s) (h₁ : n ≤ r) (h₂ : n ≤ s) :
      range (proj r n h₁) = range (proj s n h₂) := by
    subst s
    rfl
  exact hc he.symm _ _

include compose closedRange in
theorem compatible_jets_of_closed (points : ∀ n, Nonempty (T n)) :
    ∃ a : ∀ n, T n, ∀ n, proj (n+1) n (Nat.le_succ n) (a (n+1)) = a n :=
  Spine.compatible_jets proj compose points (stable_images_of_closed proj compose closedRange)

end Jets


/-- Geometric entry for the coset argument. The caller supplies the actual
Zariski models, Chevalley's nonempty open portion of the subgroup image
closure, and the coset-image description after restricting to the transporter.
Then no eventual-stabilization or compatible-choice assumption remains. -/
theorem compatible_jets_of_coset_pieces
    {T G : ℕ → Type*} [∀ n, TopologicalSpace (T n)] [∀ n, NoetherianSpace (T n)]
    [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    (proj : ∀ m n, n ≤ m → T m → T n)
    (compose : ∀ m r n (hrm : r ≤ m) (hnr : n ≤ r) (x : T m),
      proj r n hnr (proj m r hrm x) = proj m n (hnr.trans hrm) x)
    (points : ∀ n, Nonempty (T n))
    (i : ∀ n, T n → G n) (ci : ∀ n, Continuous (i n))
    (lc : ∀ n (a : G n), Continuous fun x : G n => a * x)
    (rc : ∀ n (a : G n), Continuous fun x : G n => x * a)
    (ic : ∀ n, Continuous fun x : G n => x⁻¹)
    (pieces : ∀ m n (h : n ≤ m), ∃ (H : Subgroup (G n)) (a : G n) (U : Set (G n)),
      IsOpen U ∧ (U ∩ closure (H : Set (G n))).Nonempty ∧
      U ∩ closure (H : Set (G n)) ⊆ (H : Set (G n)) ∧
      range (proj m n h) = (i n) ⁻¹' ((fun x : G n => a * x) '' (H : Set (G n)))) :
    ∃ a : ∀ n, T n, ∀ n, proj (n+1) n (Nat.le_succ n) (a (n+1)) = a n := by
  apply compatible_jets_of_closed proj compose _ points
  intro m n h
  obtain ⟨H, a, U, hu, hhit, hinside, he⟩ := pieces m n h
  rw [he]
  exact (coset_closed H (lc n) (closed_of_open_piece H (lc n) (rc n) (ic n)
    hu hhit hinside) a).preimage (ci n)


end HigherReconstruction.JetImages
#print axioms HigherReconstruction.JetImages.closed_of_open_piece
#print axioms HigherReconstruction.JetImages.coset_closed
#print axioms HigherReconstruction.JetImages.antitone_closed_eventual
#print axioms HigherReconstruction.JetImages.stable_images_of_closed
#print axioms HigherReconstruction.JetImages.compatible_jets_of_closed
#print axioms HigherReconstruction.JetImages.compatible_jets_of_coset_pieces
