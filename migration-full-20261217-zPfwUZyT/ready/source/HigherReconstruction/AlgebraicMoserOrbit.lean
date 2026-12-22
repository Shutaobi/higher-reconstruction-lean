import HigherReconstruction.AlgebraicMoserRank
import Mathlib.Topology.Irreducible

/-!
# An alternative finite-jet Moser step: dimension and orbit comparison

The only dimension notion used by this argument is the existence of a
finite strictly increasing chain of irreducible closed subsets ending
at a specified closed set. We prove the consequence 'a proper
inclusion raises the dimension bound' by appending the larger set.

The geometric interface separates smooth orbit geometry and the
characteristic-zero bound on image dimension from the internal
argument. The topology on G × Ω is explicitly supplied: the Zariski
topology on the k-points of a product variety is not the product
topology of the Zariski k-point spaces.
-/

noncomputable section
namespace HigherReconstruction.Moser.Algebraic

open Set

section Topology
variable {Y : Type*} [TopologicalSpace Y]

/-- A chain of length n, including its top term C. -/
def ChainTo (C : Set Y) (n : ℕ) : Prop :=
  ∃ c : Fin (n+1) → Set Y, StrictMono c ∧
    (∀ j, IsClosed (c j) ∧ IsIrreducible (c j)) ∧ c (Fin.last n) = C

theorem ChainTo.append {C Z : Set Y} {n : ℕ} (h : ChainTo C n) (hCZ : C ⊂ Z)
    (hz : IsClosed Z) (hz' : IsIrreducible Z) : ChainTo Z (n+1) := by
  obtain ⟨c, hc, hclosed, htop⟩ := h
  refine ⟨Fin.lastCases Z c, ?_, ?_, Fin.lastCases_last⟩
  · intro a b e
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact (lt_irrefl _ e).elim
      | cast i =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        apply lt_of_le_of_lt _ hCZ
        rw [← htop]
        exact hc.monotone (Fin.le_last i)
    | cast j =>
      induction a using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) e).elim
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        exact hc (Fin.castSucc_lt_castSucc_iff.mp e)
  · intro j
    induction j using Fin.lastCases with
    | last => simpa using And.intro hz hz'
    | cast i => simpa using hclosed i

theorem equal_closed_of_height {C Z : Set Y} {r : ℕ} (sub : C ⊆ Z)
    (hz : IsClosed Z) (irr : IsIrreducible Z) (lo : ChainTo C r)
    (hi : ¬ ChainTo Z (r+1)) : C = Z := by
  by_contra hne
  exact hi (lo.append (lt_of_le_of_ne sub hne) hz irr)

/-- Elementary part of orbit local closedness: a locally closed set
is the intersection of its closure and an ambient open subset. -/
theorem relative_open {S U C : Set Y} (hc : IsClosed C) (e : S = U ∩ C) :
    S = U ∩ closure S := by
  apply le_antisymm
  · exact subset_inter (e ▸ inter_subset_left) subset_closure
  · rw [e]
    exact inter_subset_inter_right _ (closure_minimal inter_subset_right hc)

end Topology

section Orbits
variable {G Ω V : Type*} [Group G] [MulAction G V] [TopologicalSpace V]

def orbitSet (x : V) : Set V := Set.range (fun g : G => g • x)
def saturate (u : Ω → V) : G × Ω → V := fun gt => gt.1 • u gt.2
def satClosure (u : Ω → V) : Set V := closure (Set.range (saturate (G := G) u))

omit [TopologicalSpace V] in
theorem orbit_nonempty (x : V) : (orbitSet (G := G) x).Nonempty := ⟨1 • x, 1, rfl⟩

theorem orbit_sub_sat_closure (u : Ω → V) (t : Ω) :
    closure (orbitSet (G := G) (u t)) ⊆ satClosure (G := G) u :=
  closure_mono (fun _ ⟨g, hg⟩ => ⟨(g,t), hg⟩)

omit [TopologicalSpace V] in
theorem orbit_of_intersection {x y : V}
    (h : (orbitSet (G := G) x ∩ orbitSet (G := G) y).Nonempty) :
    ∃ g : G, g • x = y := by
  obtain ⟨z, ⟨a, ha⟩, b, hb⟩ := h
  change a • x = z at ha
  change b • y = z at hb
  exact ⟨b⁻¹ * a, by rw [mul_smul, ha, ← hb, inv_smul_smul]⟩

/-- For each orbit only local closedness and an attained lower height
are used. The upper height of the whole saturation is independent of
the individual orbit facts. No orbit-equality input appears. -/
theorem same_orbit (u : Ω → V) {r : ℕ} (t₀ t₁ : Ω)
    (hz : IsIrreducible (satClosure (G := G) u))
    (upper : ¬ ChainTo (satClosure (G := G) u) (r+1))
    (lower : ∀ t, ChainTo (closure (orbitSet (G := G) (u t))) r)
    (locallyClosed : ∀ t, ∃ U C : Set V, IsOpen U ∧ IsClosed C ∧
      orbitSet (G := G) (u t) = U ∩ C) :
    ∃ g : G, g • u t₀ = u t₁ := by
  have eq (t : Ω) : closure (orbitSet (G := G) (u t)) = satClosure (G := G) u :=
    equal_closed_of_height (orbit_sub_sat_closure u t) isClosed_closure hz (lower t) upper
  obtain ⟨U₀, C₀, hU₀, hC₀, e₀⟩ := locallyClosed t₀
  obtain ⟨U₁, C₁, hU₁, hC₁, e₁⟩ := locallyClosed t₁
  have e₀' := relative_open hC₀ e₀
  have e₁' := relative_open hC₁ e₁
  rw [eq t₀] at e₀'
  rw [eq t₁] at e₁'
  have h₀ : (satClosure (G := G) u ∩ U₀).Nonempty := by
    rw [inter_comm, ← e₀']
    exact orbit_nonempty _
  have h₁ : (satClosure (G := G) u ∩ U₁).Nonempty := by
    rw [inter_comm, ← e₁']
    exact orbit_nonempty _
  obtain ⟨x, hx, hx₀, hx₁⟩ := hz.isPreirreducible U₀ U₁ hU₀ hU₁ h₀ h₁
  apply orbit_of_intersection
  rw [e₀', e₁']
  exact ⟨x, ⟨hx₀, hx⟩, ⟨hx₁, hx⟩⟩

theorem irreducible_satClosure (u : Ω → V) (τ : TopologicalSpace (G × Ω))
    (src : @IsIrreducible (G × Ω) τ Set.univ)
    (hf : @Continuous (G × Ω) V τ _ (saturate (G := G) u)) :
    IsIrreducible (satClosure (G := G) u) := by
  letI := τ
  have h := (src.image _ hf.continuousOn).closure
  simpa [satClosure, Set.image_univ] using h

end Orbits

section Geometry

variable {k G Ω D V : Type*} [Field k] [Group G] [MulAction G V] [TopologicalSpace V]
  [AddCommGroup D] [Module k D] [AddCommGroup V] [Module k V]

/-- The actual geometry still needed to apply the alternative to a
jet group. dF must be the differential of the saturation morphism in
left-translation coordinates; L(t) is that of the orbit map at 1.
Orbit geometry supplies local closedness and the orbit dimension.
Generic smoothness in characteristic zero supplies the upper bound. -/
structure OrbitBridge (u : Ω → V) (L : Ω → D →ₗ[k] V)
    (dF : G × Ω → (D × k) →ₗ[k] V) : Prop where
  source : ∃ τ : TopologicalSpace (G × Ω),
    @IsIrreducible (G × Ω) τ Set.univ ∧ @Continuous (G × Ω) V τ _ (saturate (G := G) u)
  localOrbit : ∀ t, ∃ U C : Set V, IsOpen U ∧ IsClosed C ∧ orbitSet (G := G) (u t) = U ∩ C
  orbitLower : ∀ t, ChainTo (closure (orbitSet (G := G) (u t))) (Module.finrank k (LinearMap.range (L t)))
  imageUpper : ∀ r : ℕ,
    (∀ gt, Module.finrank k (LinearMap.range (dF gt)) ≤ r) →
    ¬ ChainTo (satClosure (G := G) u) (r+1)

/-- Algebraic finite-dimensional orbit comparison, conditional only on
the displayed geometric interfaces and the tangent/differential
identification; it does not assume the integrated path. -/
theorem mappable_of_tangent {E : Submodule k V} {L : Ω → D →ₗ[k] V} {u : Ω → V}
    {dF : G × Ω → (D × k) →ₗ[k] V} (gLin : G → V ≃ₗ[k] V)
    {Δ : V} (hΔ : Δ ∈ E) (ranks : ∀ t, LinearMap.range (L t) = E)
    (calcD : ∀ gt, dF gt = differential (gLin gt.1) (L gt.2) Δ)
    (geo : OrbitBridge u L dF) (t₀ t₁ : Ω) : ∃ g : G, g • u t₀ = u t₁ := by
  obtain ⟨τ, src, hf⟩ := geo.source
  apply same_orbit u (r := Module.finrank k E) t₀ t₁ (irreducible_satClosure u τ src hf)
    _ _ geo.localOrbit
  · apply geo.imageUpper
    intro gt
    rw [calcD gt, differential_rank (gLin gt.1) (ranks gt.2) hΔ]
  · intro t
    rw [← ranks t]
    exact geo.orbitLower t

end Geometry

#print axioms ChainTo.append
#print axioms equal_closed_of_height
#print axioms same_orbit
#print axioms mappable_of_tangent


section Pencil
variable {k G D V : Type*} [Field k] [Group G] [MulAction G V] [TopologicalSpace V]
  [AddCommGroup D] [Module k D] [AddCommGroup V] [Module k V]

def Principal (p : Polynomial k) := {t : k // p.eval t ≠ 0}

omit [TopologicalSpace V] in
theorem tangent_blend (A : D →ₗ[k] (V →ₗ[k] V)) (W V' : V) (t : k) :
    A.flip (pencil W V' t) = blend (A.flip W) (A.flip V') t := by
  ext d
  simp [LinearMap.flip_apply, pencil, blend, map_add, map_smul]

def pencilPoints (p : Polynomial k) (W V' : V) : Principal p → V :=
  fun t => pencil W V' t.val

def pencilTangent (p : Polynomial k) (A : D →ₗ[k] (V →ₗ[k] V)) (W V' : V) :
    Principal p → D →ₗ[k] V := fun t => A.flip (pencilPoints p W V' t)

def pencilD (p : Polynomial k) (gLin : G → V ≃ₗ[k] V)
    (A : D →ₗ[k] (V →ₗ[k] V)) (W V' : V) :
    G × Principal p → (D × k) →ₗ[k] V :=
  fun gt => differential (gLin gt.1) (pencilTangent p A W V' gt.2) (V' - W)

omit [Group G] [MulAction G V] [TopologicalSpace V] in
theorem pencilD_explicit (p : Polynomial k) (gLin : G → V ≃ₗ[k] V)
    (A : D →ₗ[k] (V →ₗ[k] V)) (W V' : V) (g : G) (t : Principal p) (d : D) (u : k) :
    pencilD p gLin A W V' (g,t) (d,u) =
      (liftLinear (gLin g).toLinearMap 0
        (liftLinear LinearMap.id (A d) (pencil W V' t.val, u • (V' - W)))).2 := by
  change gLin g (A d (pencil W V' t.val) + u • (V' - W)) = _
  simp [liftLinear]

omit [TopologicalSpace V] in
theorem zero_image_case {E : Submodule k V} {W V' : V} (hΔ : V' - W ∈ E)
    (e : E = ⊥) : V' = W := by
  rw [e, Submodule.mem_bot] at hΔ
  exact sub_eq_zero.mp hΔ

/-- From two identical endpoint tangent images, find a common orbit
over the same field. The orbit bridge is the external geometry
interface for the chosen principal open; the matrix calculations
and the final orbit comparison are proved here. -/
theorem endpoints_of_bridge (gLin : G → V ≃ₗ[k] V) (A : D →ₗ[k] (V →ₗ[k] V))
    (W V' : V) {E : Submodule k V} [FiniteDimensional k E]
    (h₀ : LinearMap.range (A.flip W) = E) (h₁ : LinearMap.range (A.flip V') = E)
    (hΔ : V' - W ∈ E)
    (bridge : ∀ p : Polynomial k, p.eval 0 = 1 → p.eval 1 = 1 →
      OrbitBridge (pencilPoints p W V') (pencilTangent p A W V') (pencilD p gLin A W V')) :
    ∃ g : G, g • W = V' := by
  obtain ⟨p, hp₀, hp₁, _, h⟩ := principal_open h₀ h₁
  let t₀ : Principal p := ⟨0, fun z => one_ne_zero (hp₀.symm.trans z)⟩
  let t₁ : Principal p := ⟨1, fun z => one_ne_zero (hp₁.symm.trans z)⟩
  have hP (t : Principal p) : LinearMap.range (pencilTangent p A W V' t) = E := by
    change LinearMap.range (A.flip (pencil W V' t.val)) = E
    rw [tangent_blend]
    exact h t.val t.property
  obtain ⟨g, hg⟩ := mappable_of_tangent gLin hΔ hP (fun _ => rfl) (bridge p hp₀ hp₁) t₀ t₁
  exact ⟨g, by simpa [pencilPoints, pencil, t₀, t₁] using hg⟩

end Pencil

#print axioms pencilD_explicit
#print axioms endpoints_of_bridge

end HigherReconstruction.Moser.Algebraic
