import Mathlib.RingTheory.Flat.Basic

open scoped TensorProduct

namespace HigherReconstruction.FiniteCechArc

private theorem crossTensor {R U V X Y : Type*} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y]
    [Module R U] [Module R V] [Module R X] [Module R Y]
    (a : U →ₗ[R] V) (b : X →ₗ[R] Y) (t : U ⊗[R] X) :
    b.lTensor V (a.rTensor X t) = a.rTensor Y (b.lTensor U t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u x => simp
  | add s t hs ht => simp [hs, ht]

/-- Flatness is on the quotient G, not on the arbitrary base-change module B. -/
theorem pureTensorMono {R K F G : Type*} [CommRing R]
    [AddCommGroup K] [AddCommGroup F] [AddCommGroup G]
    [Module R K] [Module R F] [Module R G] [Module.Flat R G]
    (i : K →ₗ[R] F) (d : F →ₗ[R] G) (hi : Function.Injective i)
    (h : Function.Exact i d) (hd : Function.Surjective d)
    (B : Type*) [AddCommGroup B] [Module R B] :
    Function.Injective (i.lTensor B) := by
  classical
  let P := B →₀ R
  let π : P →ₗ[R] B := Finsupp.linearCombination R (id : B → B)
  have hπ : Function.Surjective π :=
    Finsupp.linearCombination_surjective R Function.surjective_id
  let j := (LinearMap.ker π).subtype
  have heπ : Function.Exact j π := LinearMap.exact_subtype_ker_map π
  letI : Module.Flat R P := Module.Flat.finsupp B
  have zeroRead (x : B ⊗[R] K) (hx : i.lTensor B x = 0) : x = 0 := by
    obtain ⟨t, rfl⟩ := LinearMap.rTensor_surjective K hπ x
    have hz : π.rTensor F (i.lTensor P t) = 0 := (crossTensor π i t).symm.trans hx
    obtain ⟨w, hw⟩ := ((_root_.rTensor_exact F heπ hπ) _).mp hz
    have hw0 : d.lTensor (LinearMap.ker π) w = 0 := by
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := G) j
        (LinearMap.ker π).injective_subtype
      rw [map_zero, ← crossTensor j d w, hw]
      exact (_root_.lTensor_exact P h hd).apply_apply_eq_zero t
    obtain ⟨w', hw'⟩ := ((_root_.lTensor_exact (LinearMap.ker π) h hd) _).mp hw0
    have ht : j.rTensor K w' = t := by
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := P) i hi
      rw [crossTensor j i w', hw', hw]
    exact (congrArg (π.rTensor K) ht.symm).trans
      ((_root_.rTensor_exact K heπ hπ).apply_apply_eq_zero w')
  intro x y hxy
  exact sub_eq_zero.mp (zeroRead (x - y) (by rw [map_sub, hxy, sub_self]))

/-- The non-split descending step for a tail of flat modules. -/
theorem flatSource {R K F G : Type*} [CommRing R]
    [AddCommGroup K] [AddCommGroup F] [AddCommGroup G]
    [Module R K] [Module R F] [Module R G] [Module.Flat R F] [Module.Flat R G]
    (i : K →ₗ[R] F) (d : F →ₗ[R] G) (hi : Function.Injective i)
    (h : Function.Exact i d) (hd : Function.Surjective d) : Module.Flat R K := by
  apply Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
  intro U V _ _ _ _ a ha x y hxy
  apply pureTensorMono i d hi h hd U
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := F) a ha
  exact (crossTensor a i x).symm.trans
    ((congrArg (i.lTensor V) hxy).trans (crossTensor a i y))

#print axioms pureTensorMono
#print axioms flatSource

end HigherReconstruction.FiniteCechArc

namespace HigherReconstruction.FiniteCechArc

section Factors

variable {R X Y Z : Type*} [CommRing R]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
  (a : X →ₗ[R] Y) (d : Y →ₗ[R] Z) (h : Function.Exact a d)

private def ontoCycles : X →ₗ[R] (LinearMap.ker d) :=
  a.codRestrict (LinearMap.ker d) (fun x => h.apply_apply_eq_zero x)

private theorem ontoCycles_surjective : Function.Surjective (ontoCycles a d h) := by
  intro z
  obtain ⟨x, hx⟩ := (h z.val).mp z.property
  exact ⟨x, Subtype.ext hx⟩

private theorem ontoCycles_exact : Function.Exact (LinearMap.ker a).subtype (ontoCycles a d h) := by
  intro x
  constructor
  · intro hx
    have hx' : a x = 0 := congrArg Subtype.val hx
    exact ⟨⟨x, hx'⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext y.property

private theorem tensorFactor (B : Type*) [AddCommGroup B] [Module R B] (x : B ⊗[R] X) :
    a.lTensor B x = (LinearMap.ker d).subtype.lTensor B ((ontoCycles a d h).lTensor B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b t => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Factors

section Bounded

variable {R : Type*} [CommRing R] (C : ℕ → Type*) [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] (d : ∀ i, C i →ₗ[R] C (i+1)) (N : ℕ)
  (terms : ∀ i, i ≤ N → Module.Flat R (C i)) (last : d N = 0)
  (tail : ∀ i, i < N → Function.Exact (d i) (d (i+1)))
  (B : Type*) [AddCommGroup B] [Module R B]

include terms last tail

/-- Bounded descent for the cycles of the original differential, including i=0.
The tensor factor B is arbitrary. Exactness and flatness are inputs only for the
original complex, not for the base-changed terms or cycles. -/
theorem boundedCycles : ∀ i, i ≤ N →
    Module.Flat R (LinearMap.ker (d i)) ∧ Function.Injective ((LinearMap.ker (d i)).subtype.lTensor B) ∧
      Function.Exact ((LinearMap.ker (d i)).subtype.lTensor B) ((d i).lTensor B) := by
  let Good (i : ℕ) : Prop := Module.Flat R (LinearMap.ker (d i)) ∧
    Function.Injective ((LinearMap.ker (d i)).subtype.lTensor B) ∧
    Function.Exact ((LinearMap.ker (d i)).subtype.lTensor B) ((d i).lTensor B)
  have base : Good N := by
    letI := terms N (Nat.le_refl N)
    have hb : Function.Bijective (LinearMap.ker (d N)).subtype := by
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      change d N x = 0
      rw [last, LinearMap.zero_apply]
    let e := LinearEquiv.ofBijective (LinearMap.ker (d N)).subtype hb
    have hbt : Function.Bijective ((LinearMap.ker (d N)).subtype.lTensor B) := (e.lTensor B).bijective
    refine ⟨Module.Flat.of_linearEquiv e, hbt.1, ?_⟩
    intro x
    constructor
    · intro _
      exact hbt.2 x
    · intro _
      rw [last, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have back (i : ℕ) (hi : i < N) (hn : Good (i+1)) : Good i := by
    letI := terms i (Nat.le_of_lt hi)
    letI : Module.Flat R (LinearMap.ker (d (i+1))) := hn.1
    let h := tail i hi
    let q := ontoCycles (d i) (d (i+1)) h
    have hq : Function.Surjective q := ontoCycles_surjective (d i) (d (i+1)) h
    have eq' : Function.Exact (LinearMap.ker (d i)).subtype q := ontoCycles_exact (d i) (d (i+1)) h
    have eT := _root_.lTensor_exact B eq' hq
    refine ⟨flatSource _ q (LinearMap.ker (d i)).injective_subtype eq' hq,
      pureTensorMono _ q (LinearMap.ker (d i)).injective_subtype eq' hq B, ?_⟩
    intro x
    constructor
    · intro hx
      apply (eT x).mp
      apply hn.2.1
      rw [map_zero, ← tensorFactor (d i) (d (i+1)) h B x]
      exact hx
    · intro hx
      rw [tensorFactor (d i) (d (i+1)) h B x, (eT x).mpr hx, map_zero]
  have descend : ∀ k i : ℕ, i + k = N → Good i := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have e : i = N := by simpa using hk
      subst i
      exact base
    | succ k ih =>
      intro i hk
      exact back i (by omega) (ih (i+1) (by omega))
  intro i hi
  exact descend (N-i) i (by omega)

/-- Every original positive-degree row remains exact, even for nonflat B. -/
theorem boundedTensorExact (i : ℕ) (hi : i < N) :
    Function.Exact ((d i).lTensor B) ((d (i+1)).lTensor B) := by
  have he := (boundedCycles C d N terms last tail B (i+1) (by omega)).2.2
  let h := tail i hi
  let q := ontoCycles (d i) (d (i+1)) h
  have hq : Function.Surjective q := ontoCycles_surjective (d i) (d (i+1)) h
  intro y
  constructor
  · intro hy
    obtain ⟨v, hv⟩ := (he y).mp hy
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective B hq v
    refine ⟨x, ?_⟩
    rw [tensorFactor (d i) (d (i+1)) h B x, hx, hv]
  · rintro ⟨x, rfl⟩
    exact (he _).mpr ⟨q.lTensor B x, (tensorFactor (d i) (d (i+1)) h B x).symm⟩

/-- The actual kernel map, not an abstract equivalence of two modules.
In a complex starting in cochain degree zero these are the two H⁰s. -/
noncomputable def boundedH0 :
    B ⊗[R] (LinearMap.ker (d 0)) ≃ₗ[R] (LinearMap.ker ((d 0).lTensor B)) := by
  let v := boundedCycles C d N terms last tail B 0 (Nat.zero_le N)
  let inc := (LinearMap.ker (d 0)).subtype.lTensor B
  let g : B ⊗[R] (LinearMap.ker (d 0)) →ₗ[R] (LinearMap.ker ((d 0).lTensor B)) :=
    inc.codRestrict _ (fun t => v.2.2.apply_apply_eq_zero t)
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y e
    exact v.2.1 (congrArg Subtype.val e)
  · intro z
    obtain ⟨x, hx⟩ := (v.2.2 z.val).mp z.property
    exact ⟨x, Subtype.ext hx⟩

theorem boundedH0_tmul (b : B) (z : LinearMap.ker (d 0)) :
    (boundedH0 C d N terms last tail B (b ⊗ₜ[R] z)).val = b ⊗ₜ[R] (z : C 0) := rfl

#print axioms boundedCycles
#print axioms boundedTensorExact
#print axioms boundedH0
#print axioms boundedH0_tmul

end Bounded
end HigherReconstruction.FiniteCechArc
