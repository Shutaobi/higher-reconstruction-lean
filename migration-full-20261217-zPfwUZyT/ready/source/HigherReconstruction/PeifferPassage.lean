import HigherReconstruction.PeifferEdge

/-!
# First-section passage from strict two-term data

The ternary products here are computed, and no passage of minimal
isomorphisms along edges is an input. The remaining geometric obligation
is to realize the actual truncation and its arrows by this strict diagram,
including the cohomology coordinates. A diagram of raw arrows with
arbitrary assigned cohomology maps is not this realization.
-/
noncomputable section

namespace HigherReconstruction.TwoTerm

open PeifferLinear PeifferBridge FixedPhi

variable {k : Type*} [Field k] {I : Type*}
  {A : I → Type*} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]

/-- The two-term presentations with chosen linear lifts. A nonzero
degree-zero quotient admits these lifts by Extension.choices_exist.
The distinguished coefficient coordinates are independent of that choice. -/
structure Family (k : Type*) [Field k] {I : Type*} (A : I → Type*)
    [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] where
  even : I → Type*
  odd : I → Type*
  [evenRing : ∀ i, Ring (even i)]
  [evenAlg : ∀ i, Algebra k (even i)]
  [oddAdd : ∀ i, AddCommGroup (odd i)]
  [oddModule : ∀ i, Module k (odd i)]
  model : ∀ i, Extension k (A i) (even i) (odd i)
  choice : ∀ i, (model i).Choice
  C : I → Type*
  M : I → Type*
  [comm : ∀ i, CommRing (C i)]
  [add : ∀ i, AddCommGroup (M i)]
  [scalar : ∀ i, Module k (M i)]
  [central : ∀ i, Module (C i) (M i)]
  [compat : ∀ i, SMulCommClass (C i) k (M i)]
  act : ∀ i, FixedPhi.Actions k (C i) (A i) (M i)
  coeff : ∀ i, Coefficients (model i) (choice i) (act i)

attribute [instance] Family.evenRing Family.evenAlg Family.oddAdd Family.oddModule
  Family.comm Family.add Family.scalar Family.central Family.compat

namespace Family

variable (F : Family k A)

/-- No cycle, class, or BKS comparison is supplied by the caller. -/
def first : FirstModels k A where
  C := F.C
  M := F.M
  comm := F.comm
  add := F.add
  scalar := F.scalar
  central := F.central
  compat := F.compat
  act := F.act
  ternary i := minimal (F.coeff i) (F.choice i)

variable {H : I → ℤ → Type*} [∀ i n, AddCommGroup (H i n)]
  [∀ i n, Module k (H i n)] {P : I → I → Type*}

/-- Only a raw, degreewise strict map and the interpretation of its two
cohomology maps. No equivalence on coefficients or assertion about
ternary products belongs to this structure. -/
structure Realization (p : Maps k A H P) where
  label : ∀ i, F.M i ≃ₗ[k] H i (-1)
  arrow : ∀ i j, P i j → StrictMap (F.model i) (F.model j)
  base : ∀ i j f z,
    (F.model j).q ((arrow i j f).even z) = p.base i j f ((F.model i).q z)
  coeff : ∀ i j f x, label j ((arrow i j f).onCoeff (F.coeff i) (F.coeff j) x) =
    p.other i j f (-1) (by decide) (label i x)

namespace Realization

variable {F} {p : Maps k A H P}
  (R : F.Realization p) (i j : I) (f : p.FirstSection i j)

theorem over : (R.arrow i j f.val).Over (p.read (fun n => n = -1) i j f) :=
  R.base i j f.val

/-- Quasi-isomorphism in degree −1 is checked on the specific recorded
cohomology arrow. Bijectivity of the induced coefficient map follows. -/
theorem coeff_bijective :
    Function.Bijective ((R.arrow i j f.val).onCoeff (F.coeff i) (F.coeff j)) := by
  let v := LinearEquiv.ofBijective (p.other i j f.val (-1) (by decide))
    (f.property.2 (-1) (by decide) rfl)
  let e := (R.label i).trans (v.trans (R.label j).symm)
  have h : ⇑((R.arrow i j f.val).onCoeff (F.coeff i) (F.coeff j)) = ⇑e := by
    funext x
    apply (R.label j).injective
    rw [R.coeff]
    exact ((R.label j).apply_symm_apply (v (R.label i x))).symm
  rw [h]
  exact e.bijective

/-- Construct the precise per-edge term previously requested by Passage. -/
def transfer : F.first.Iso i j :=
  (R.arrow i j f.val).canonicalEdge (F.coeff i) (F.coeff j)
    (R.over i j f) (R.coeff_bijective i j f) (F.choice i) (F.choice j)

theorem transfer_comm : (R.transfer i j f).h0 = p.read (fun n => n = -1) i j f := rfl

variable {E T : I → I → Type*} {X Y : I} {Full First : Type*}
  {m : Maps k A H E} {t : Maps k A H T} {ρ : Full → First}

/-- Assemble the passage without accepting a minimal-model map as an input. -/
def passage (coordinates : First ≃ F.first.Iso X Y)
    (unitData : UnitDiagram m X Y (fun g => (coordinates (ρ g)).h0))
    (nonpos : ∀ n : ℤ, 0 < n → Subsingleton (H X n))
    (cut : Trim m t (fun n => n < 0))
    (project : Trim t p (fun n => n = -1)) : Passage m t p F.first X Y ρ where
  coordinates := coordinates
  unit := unitData
  nonpos_X := nonpos
  cut := cut
  project := project
  transfer := R.transfer
  transfer_comm := R.transfer_comm

section Integrated

variable {Sections : ℕ → Type*} {ρ₁ : Full → Sections 1} {S₁ S₂ : Type*}
    [DecidableEq S₁] [DecidableEq S₂]

include R in
/-- The fixed-map criterion at the explicit γ's. The comparison on each
first-section edge is constructed from the strict map; no BKS class
comparison, per-edge minimal isomorphism or zigzag lift is a hypothesis.
The tower, duality, geometric truncations, and adjunction identifications
still have to be realized by the intended objects. -/
theorem fixedPhi_from_strict [Finite (MaximalSpectrum (F.C Y))]
    {O Z ι : Type*} [CommRing O] [Ring Z] [Algebra O Z]
    [Module O (F.M Y)] [Fintype ι]
    (coordinates : Sections 1 ≃ F.first.Iso X Y)
    (unitData : UnitDiagram m X Y (fun g => (coordinates (ρ₁ g)).h0))
    (nonpos : ∀ n : ℤ, 0 < n → Subsingleton (H X n))
    (cut : Trim m t (fun n => n < 0))
    (project : Trim t p (fun n => n = -1))
    (frame : DualFrame (F.act Y) O Z ι)
    (depth : Spine.Postnikov k 1 Sections Full S₁ S₂ ρ₁)
    (cy₁ : ∀ g u v, Spine.CYPair k (u = v) ((depth.compare g).source.ext u v))
    (cy₂ : ∀ g u v, Spine.CYPair k (u = v) ((depth.compare g).target.ext u v))
    (change : ∀ φ : A X ≃ₐ[k] A Y, Change (F.act X) (F.act Y) φ)
    (u : (F.model X).Choice) (v : (F.model Y).Choice) :
    Spine.FixedCriterion (fun z : Zig m.DG X Y => z.h0 (m.read (fun _ => True)))
      (fun φ => (change φ).transportEquiv)
      (cyclic (F.C X) ((F.act X).kappa ((F.coeff X).cycle u)))
      (cyclic (F.C Y) ((F.act Y).kappa ((F.coeff Y).cycle v))) := by
  rw [(F.coeff X).cyclic_transfer (canonical (F.coeff X) (F.choice X)).toTransfer u,
      (F.coeff Y).cyclic_transfer (canonical (F.coeff Y) (F.choice Y)).toTransfer v]
  letI : Finite (MaximalSpectrum (F.first.C Y)) := inferInstanceAs (Finite (MaximalSpectrum (F.C Y)))
  letI : Module O (F.first.M Y) := inferInstanceAs (Module O (F.M Y))
  exact (R.passage coordinates unitData nonpos cut project).fixedPhi
    frame depth cy₁ cy₂ change

end Integrated

end Realization
end Family
end HigherReconstruction.TwoTerm
end
#print axioms HigherReconstruction.TwoTerm.Family.Realization.coeff_bijective
#print axioms HigherReconstruction.TwoTerm.Family.Realization.transfer
#print axioms HigherReconstruction.TwoTerm.Family.Realization.transfer_comm
#print axioms HigherReconstruction.TwoTerm.Family.Realization.passage
#print axioms HigherReconstruction.TwoTerm.Family.Realization.fixedPhi_from_strict
