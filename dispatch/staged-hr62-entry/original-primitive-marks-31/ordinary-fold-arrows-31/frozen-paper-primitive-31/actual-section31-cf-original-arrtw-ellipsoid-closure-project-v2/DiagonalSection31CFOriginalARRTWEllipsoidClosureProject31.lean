import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
import Mathlib.Topology.ContinuousOn

/-! Forgetting on the closure in the actual all-subset ARRTW ellipsoid
product. This is the product of normalized labelled subsets, NOT the
pair-versus-pair ratio product. The morphism exists by taking the
preimage of the target closure under the continuous retained-coordinate
projection. No smoothness, atlas or Stokes comparison is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

/-- The actual ellipsoid inherits the product-subtype topology. The
carrier is an opaque-to-instances type alias in its defining module. -/
instance cf31ARRTWEllipsoidTopology31 {J : Type*} [Fintype J] :
    TopologicalSpace (CF31ARRTWEllipsoid J) :=
  TopologicalSpace.induced (fun z : CF31ARRTWEllipsoid J => z.val) inferInstance

abbrev CF31ARRTWEllipsoidProduct31 (b m : ℕ) :=
  (S : CF31ARRTWRetainedSubset31 b m) → CF31ARRTWEllipsoid (↥S.val)

variable {b m c n : ℕ}

def cf31ARRTWEllipsoidProject31 (σ : CFDoubleLabels31 c n ↪ CFDoubleLabels31 b m)
    (S : CF31ARRTWRetainedSubset31 c n)
    (z : CF31ARRTWEllipsoid (↥(cf31ARRTWRetainedImage31 σ S).val)) :
    CF31ARRTWEllipsoid (↥S.val) := by
  let B := S.val.map σ
  let v : ↥S.val → ℝ × ℝ := fun ⟨j, hj⟩ =>
    z.val ⟨σ j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
  let f : ↥S.val ≃ ↥B := Equiv.ofBijective
    (fun ⟨j,hj⟩ => ⟨σ j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact Subtype.ext (σ.injective (congrArg Subtype.val h))
      · rintro ⟨j,hj⟩
        rcases Finset.mem_map.mp hj with ⟨i,hi,e⟩
        exact ⟨⟨i,hi⟩,Subtype.ext e⟩)
  have hs (g : ℝ × ℝ → ℝ) : (∑ j, g (v j)) = ∑ j : ↥B, g (z.val j) :=
    Equiv.sum_comp f (fun j => g (z.val j))
  refine ⟨v, ?_, ?_, ?_⟩
  · exact (hs Prod.fst).trans z.property.1
  · exact (hs Prod.snd).trans z.property.2.1
  · exact (hs (fun x => x.1^2+x.2^2)).trans z.property.2.2

def cf31ARRTWEllipsoidProduct_restrict31 (σ : CFDoubleLabels31 c n ↪ CFDoubleLabels31 b m)
    (z : CF31ARRTWEllipsoidProduct31 b m) : CF31ARRTWEllipsoidProduct31 c n :=
  fun S => cf31ARRTWEllipsoidProject31 σ S (z (cf31ARRTWRetainedImage31 σ S))

theorem cf31ARRTWEllipsoidProduct_restrict_continuous31
    (σ : CFDoubleLabels31 c n ↪ CFDoubleLabels31 b m) :
    Continuous (cf31ARRTWEllipsoidProduct_restrict31 σ) := by
  apply continuous_pi
  intro S
  unfold cf31ARRTWEllipsoidTopology31
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  change Continuous (fun z : CF31ARRTWEllipsoidProduct31 b m =>
    (z (cf31ARRTWRetainedImage31 σ S)).val
      ⟨σ j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩)
  have hf : Continuous
      (fun w : CF31ARRTWEllipsoid (↥(cf31ARRTWRetainedImage31 σ S).val) => w.val) :=
    continuous_induced_rng.mpr continuous_id
  exact (continuous_apply _).comp
    (hf.comp (continuous_apply (cf31ARRTWRetainedImage31 σ S)))

def cf31ARRTWOpenEllipsoidClosure31 (b m : ℕ) :=
  closure (Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m)))

theorem cf31ARRTWEllipsoidProduct_restrict_closure31
    (σ : CFDoubleLabels31 c n ↪ CFDoubleLabels31 b m)
    (F : CFConfPlus31 ℝ b m → CFConfPlus31 ℝ c n)
    (read : ∀ (U : CFConfPlus31 ℝ b m) j,
      cf31DoubleOpenPoint (F U) j = cf31DoubleOpenPoint U (σ j)) :
    Set.MapsTo (cf31ARRTWEllipsoidProduct_restrict31 σ)
      (cf31ARRTWOpenEllipsoidClosure31 b m) (cf31ARRTWOpenEllipsoidClosure31 c n) := by
  let f := cf31ARRTWEllipsoidProduct_restrict31 σ
  have hc : IsClosed (f ⁻¹' cf31ARRTWOpenEllipsoidClosure31 c n) := by
    apply IsClosed.preimage (cf31ARRTWEllipsoidProduct_restrict_continuous31 σ)
    exact isClosed_closure
  have hi : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m)) ⊆
      f ⁻¹' cf31ARRTWOpenEllipsoidClosure31 c n := by
    rintro _ ⟨U, rfl⟩
    change cf31ARRTWEllipsoidProduct_restrict31 σ (cf31ARRTWOpenEllipsoid31 U) ∈
      cf31ARRTWOpenEllipsoidClosure31 c n
    apply subset_closure
    refine ⟨F U, ?_⟩
    funext S
    apply Subtype.ext
    funext j
    exact cf31ARRTWOpenEllipsoid_forget_read31 U (F U) σ (read U) S j
  exact closure_minimal hi hc

#print axioms cf31ARRTWEllipsoidProject31
#print axioms cf31ARRTWEllipsoidProduct_restrict_continuous31
#print axioms cf31ARRTWEllipsoidProduct_restrict_closure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
