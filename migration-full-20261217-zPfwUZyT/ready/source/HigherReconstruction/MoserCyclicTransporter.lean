import HigherReconstruction.MoserJetCyclicAction
import HigherReconstruction.Spine
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Actual cyclic transporter cosets and their images

The cosets below are subsets of the verified jet automorphism groups
and are defined using the actual cyclic quotients. No Zariski topology
or closedness of the truncation images is assumed.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set

variable {k X : Type*} [Field k] {m n : ℕ}

def cyclicStab (C : CyclicJet k X n) : Subgroup (JetAut k X n) where
  carrier := {g | g • C = C}
  one_mem' := one_smul _ _
  mul_mem' := by
    intro g f hg hf
    change g • C = C at hg
    change f • C = C at hf
    change (g*f) • C = C
    rw [mul_smul, hf, hg]
  inv_mem' := by
    intro g hg
    change g • C = C at hg
    change g⁻¹ • C = C
    exact (congrArg (fun z : CyclicJet k X n => g⁻¹ • z) hg).symm.trans
      (inv_smul_smul g C)

def cyclicTransporter (U V : CyclicJet k X n) : Set (JetAut k X n) :=
  {g | g • U = V}

/-- When nonempty, the transporter is the actual left coset g Stab(U),
with representative any chosen transporter g. -/
theorem transporter_coset {U V : CyclicJet k X n} {g : JetAut k X n}
    (hg : g ∈ cyclicTransporter U V) :
    cyclicTransporter U V = (fun s : JetAut k X n => g*s) '' (cyclicStab U : Set _) := by
  change g • U = V at hg
  ext f
  constructor
  · intro hf
    change f • U = V at hf
    refine ⟨g⁻¹*f, ?_, ?_⟩
    · change (g⁻¹*f) • U = U
      rw [mul_smul, hf, ← hg, inv_smul_smul]
    · change g * (g⁻¹ * f) = f
      rw [← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨s,hs,rfl⟩
    change s • U = U at hs
    change (g*s) • U = V
    rw [mul_smul, hs, hg]

theorem transporter_empty_or_coset (U V : CyclicJet k X n) :
    cyclicTransporter U V = ∅ ∨
    ∃ g ∈ cyclicTransporter U V,
      cyclicTransporter U V = (fun s : JetAut k X n => g*s) '' (cyclicStab U : Set _) := by
  rcases (cyclicTransporter U V).eq_empty_or_nonempty with e | ⟨g,hg⟩
  · exact Or.inl e
  · exact Or.inr ⟨g,hg,transporter_coset hg⟩

theorem drop_transporter (h : n ≤ m) {U V : CyclicJet k X m} {g : JetAut k X m}
    (hg : g ∈ cyclicTransporter U V) :
    JetAut.drop h g ∈ cyclicTransporter (cyclicRest h U) (cyclicRest h V) := by
  change g • U = V at hg
  change JetAut.drop h g • cyclicRest h U = cyclicRest h V
  rw [← cyclicRest_action, hg]

theorem stabilizer_image_le (h : n ≤ m) (U : CyclicJet k X m) :
    (cyclicStab U).map (JetAut.drop h) ≤ cyclicStab (cyclicRest h U) := by
  rintro f ⟨g,hg,rfl⟩
  exact drop_transporter h (U := U) (V := U) hg

theorem transporter_image_subset (h : n ≤ m) (U V : CyclicJet k X m) :
    JetAut.drop h '' cyclicTransporter U V ⊆
      cyclicTransporter (cyclicRest h U) (cyclicRest h V) := by
  rintro _ ⟨g,hg,rfl⟩
  exact drop_transporter h hg

/-- Identify the image exactly, with the image subgroup rather than
the full stabilizer downstairs. No surjectivity on transporters. -/
theorem transporter_image_coset (h : n ≤ m) {U V : CyclicJet k X m} {g : JetAut k X m}
    (hg : g ∈ cyclicTransporter U V) :
    JetAut.drop h '' cyclicTransporter U V =
      (fun s : JetAut k X n => JetAut.drop h g * s) ''
        ((cyclicStab U).map (JetAut.drop h) : Set _) := by
  rw [transporter_coset hg, Set.image_image, Subgroup.coe_map, Set.image_image]
  exact congrArg (fun f : JetAut k X m → JetAut k X n => f '' (cyclicStab U : Set _))
    (funext fun s => (JetAut.drop h).map_mul g s)

abbrev TransportAt (W V : WordSeries k X) (n : ℕ) :=
  ↥(cyclicTransporter (cyclicCut n W) (cyclicCut n V))

def transportDrop (W V : WordSeries k X) (m n : ℕ) (h : n ≤ m) :
    TransportAt W V m → TransportAt W V n := fun T =>
  ⟨JetAut.drop h T.val, drop_transporter h T.property⟩

theorem transportDrop_trans (W V : WordSeries k X)
    (m j n : ℕ) (e : j ≤ m) (h : n ≤ j) (T : TransportAt W V m) :
    transportDrop W V j n h (transportDrop W V m j e T) =
      transportDrop W V m n (h.trans e) T :=
  Subtype.ext (JetAut.drop_trans h e T.val)

theorem transport_points_from_order_two (W V : WordSeries k X)
    (points : ∀ n, 2 ≤ n → Nonempty (TransportAt W V n)) :
    ∀ n, Nonempty (TransportAt W V n) := by
  intro n
  by_cases h : 2 ≤ n
  · exact points n h
  · obtain ⟨P⟩ := points 2 (le_refl 2)
    exact ⟨transportDrop W V 2 n (by omega) P⟩

/-- An exact boundary of the remaining geometry: once the actual
transporter images stabilize, the existing selection argument applies
to these concrete types, and their compatible points really realize a
formal cyclic right equivalence. No stabilization is proved here. -/
theorem cyclic_right_equivalence_of_stable [Fintype X] (W V : WordSeries k X)
    (points : ∀ n, Nonempty (TransportAt W V n))
    (stable : HigherReconstruction.Spine.StableImages (transportDrop W V)) :
    ∃ A : JetTower k X (fun _ : X => 1),
      ArrowApprox (fun _ : X => 1) (allComms k (fun _ : X => 1))
        ((A.toEquiv W).val - V.val) := by
  obtain ⟨T,hT⟩ := HigherReconstruction.Spine.compatible_jets (transportDrop W V)
    (transportDrop_trans W V) points stable
  let A : ∀ n, JetAut k X n := fun n => (T n).val
  have c (n : ℕ) : JetAut.drop (Nat.le_succ n) (A (n+1)) = A n :=
    congrArg Subtype.val (hT n)
  exact ⟨JetTower.ofAutSteps A c,
    cyclic_transport_limit A c W V (fun n => (T n).property)⟩

#print axioms cyclicStab
#print axioms transporter_coset
#print axioms transporter_empty_or_coset
#print axioms drop_transporter
#print axioms stabilizer_image_le
#print axioms transporter_image_coset
#print axioms transportDrop_trans
#print axioms transport_points_from_order_two
#print axioms cyclic_right_equivalence_of_stable

end HigherReconstruction.Moser.InverseLimit

