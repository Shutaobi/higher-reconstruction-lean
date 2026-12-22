import HROriginalKMNativePullbackRange

/-! Closed graph locality in a genuine target open cover, with no
new closed-immersion class.  The data are actual Scheme pullbacks.
The proof checks the image of every closed set, and all prime
points, rather than only closed points or the common dense open. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
universe u v

variable {X Y : Scheme.{u}} (C : Scheme.OpenCover.{v} Y) (f : X ⟶ Y)

structure Data where
  localSource : C.I₀ → Scheme.{u}
  intoSource : ∀ a, localSource a ⟶ X
  intoTarget : ∀ a, localSource a ⟶ C.X a
  chart_pullback : ∀ a, IsPullback (intoSource a) (intoTarget a) f (C.f a)

variable {C f} (D : Data C f)

theorem Data.lift_point (a : C.I₀) (x : X) (y : C.X a)
    (h : (C.f a).base y = f.base x) :
    ∃ z : D.localSource a, (D.intoSource a).base z = x ∧ (D.intoTarget a).base z = y := by
  have hx : x ∈ Set.range (D.intoSource a).base := by
    rw [nativePullback_range (D.chart_pullback a)]
    exact ⟨y, h⟩
  obtain ⟨z, hz⟩ := hx
  refine ⟨z, hz, (C.f a).isOpenEmbedding.injective ?_⟩
  have hc : (D.intoSource a ≫ f).base z = (D.intoTarget a ≫ C.f a).base z :=
    congrArg (fun k : D.localSource a ⟶ Y => k.base z) (D.chart_pullback a).w
  rw [Scheme.comp_base_apply, Scheme.comp_base_apply, hz, ← h] at hc
  exact hc.symm

theorem Data.target_preimage_image (a : C.I₀) (U : Set X) :
    (C.f a).base ⁻¹' (f.base '' U) = (D.intoTarget a).base '' ((D.intoSource a).base ⁻¹' U) := by
  ext y
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨z, hz, hz'⟩ := D.lift_point a x y hy.symm
    refine ⟨z, ?_, hz'⟩
    change (D.intoSource a).base z ∈ U
    rwa [hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(D.intoSource a).base z, hz, ?_⟩
    rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply, (D.chart_pullback a).w]

private theorem closed_of_target_cover (T : Set Y) (h : ∀ a : C.I₀, IsClosed ((C.f a).base ⁻¹' T)) :
    IsClosed T := by
  have he : Tᶜ = ⋃ a : C.I₀, (C.f a).base '' (((C.f a).base ⁻¹' T)ᶜ) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, z, hz⟩ := C.exists_eq y
      refine Set.mem_iUnion.mpr ⟨a, z, ?_, hz⟩
      change (C.f a).base z ∉ T
      rwa [hz]
    · intro hy
      obtain ⟨a, z, hz, hy'⟩ := Set.mem_iUnion.mp hy
      change y ∉ T
      rw [← hy']
      exact hz
  rw [← isOpen_compl_iff, he]
  exact isOpen_iUnion (fun a => (C.f a).isOpenEmbedding.isOpenMap _ (h a).isOpen_compl)

variable (closed : ∀ a, Topology.IsClosedEmbedding (D.intoTarget a).base)

include closed in
theorem Data.global_injective : Function.Injective f.base := by
  intro x x' h
  obtain ⟨a, y, hy⟩ := C.exists_eq (f.base x)
  obtain ⟨z, hz, hz'⟩ := D.lift_point a x y hy
  obtain ⟨w, hw, hw'⟩ := D.lift_point a x' y (hy.trans h)
  have hwz : z = w := (closed a).injective (hz'.trans hw'.symm)
  exact hz.symm.trans ((congrArg (fun t : D.localSource a => (D.intoSource a).base t) hwz).trans hw)

include closed in
theorem Data.global_isClosedMap : IsClosedMap f.base := by
  intro U hU
  apply closed_of_target_cover (C := C)
  intro a
  rw [D.target_preimage_image]
  exact (closed a).isClosedMap _ (hU.preimage (D.intoSource a).continuous)

include closed in
theorem Data.global_closed : Topology.IsClosedEmbedding f.base :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap f.continuous
    (D.global_injective closed) (D.global_isClosedMap closed)

#print axioms Data.lift_point
#print axioms Data.target_preimage_image
#print axioms Data.global_closed

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
