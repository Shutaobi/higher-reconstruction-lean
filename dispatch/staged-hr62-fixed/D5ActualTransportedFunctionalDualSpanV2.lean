import D5ActualTransportedFunctionalExactSections

/-! Conjugate the dual span through the exact ring sections of the
given scheme isomorphism. The leaf does not assert that dual span
holds from local freeness; it genuinely transports the old span
by the actual module functor and the actual structure comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u
variable {X Y : Scheme.{u}} {T : Y.Modules} {r : ℕ}

theorem nativeActualFunctionalTransportAlongIso_dualSpan (ε : X ≅ Y) (W : X.Opens)
    (p : Fin r → (T ⟶ nativeStructureModule Y))
    (span : let V := ε.inv ⁻¹ᵁ W
      ∀ l : chartSections V T →ₗ[chartRing V] chartRing V,
        ∃ a : Fin r → chartRing V, ∀ x : chartSections V T,
          l x = ∑ i, a i * nativeActualFunctionalAt V (p i) x) :
    let N := (nativeActualBundleTransportAlongIso ε).obj T
    ∀ l : chartSections W N →ₗ[chartRing W] chartRing W,
      ∃ a : Fin r → chartRing W, ∀ x : chartSections W N,
        l x = ∑ i, a i * nativeActualFunctionalAt W
          (nativeActualFunctionalTransportAlongIso ε (p i)) x := by
  let V := ε.inv ⁻¹ᵁ W
  let N := (nativeActualBundleTransportAlongIso ε).obj T
  let R := chartRing W
  let S := chartRing V
  let M := chartSections W N
  let Z := chartSections V T
  let e : R ≃+* S := nativeActualIsoAppRingEquiv ε W
  change ∀ l : M →ₗ[R] R, ∃ a : Fin r → R, ∀ x : M,
    l x = ∑ i, a i * nativeActualFunctionalAt W (nativeActualFunctionalTransportAlongIso ε (p i)) x
  intro l
  let k : Z →ₗ[S] S :=
    { toFun := fun x => e (l x)
      map_add' := by
        intro x y
        change e (l ((x : M) + (y : M))) = e (l x) + e (l y)
        rw [l.map_add, e.map_add]
      map_smul' := by
        intro a x
        let m : M := x
        have h : ((e.symm a • m : M) : Z) = (a • x : Z) :=
          (nativeActualTransportedSections_smul_reads ε W (e.symm a) m).trans
            (congrArg (fun t : S => t • x) (e.apply_symm_apply a))
        change e (l (a • x : Z)) = a * e (l m)
        calc
          _ = e (l (e.symm a • m)) := congrArg (fun y : M => e (l y)) h.symm
          _ = e (e.symm a * l m) := congrArg (fun t : R => e t) (l.map_smul (e.symm a) m)
          _ = _ := by rw [e.map_mul, e.apply_symm_apply] }
  obtain ⟨a, ha⟩ := span k
  refine ⟨fun i => e.symm (a i), fun x => ?_⟩
  have hx : e (l x) = ∑ i : Fin r, a i * nativeActualFunctionalAt V (p i) x := ha x
  calc
    l x = e.symm (e (l x)) := (e.symm_apply_apply _).symm
    _ = e.symm (∑ i : Fin r, a i * nativeActualFunctionalAt V (p i) x) :=
      congrArg (fun t : S => e.symm t) hx
    _ = ∑ i : Fin r, e.symm (a i * nativeActualFunctionalAt V (p i) x) := map_sum e.symm _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [e.symm.map_mul, nativeActualFunctionalTransportAlongIso_reads ε W (p i) x]

#print axioms nativeActualFunctionalTransportAlongIso_dualSpan
end HigherReconstruction.D5ActualAffine
end
