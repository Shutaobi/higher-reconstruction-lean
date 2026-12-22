import HROriginalKMRawAmbientAffineProduct
import Mathlib.AlgebraicGeometry.Restrict

/-! On an arbitrary test scheme the five specified chart choices cut out a
genuine finite open intersection. All 32 intersections cover it because
each of the five given maps independently lands in one true P¹ chart. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFlip
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}}
variable (f : P1Slot → (X ⟶ markedP1 (HROriginalWireBase.Raw K)))

attribute [local instance] lineInclude_isOpen

def productFiveOpen (F : P1Slot → X.Opens) : X.Opens :=
  F none ⊓ (F (some 0) ⊓ (F (some 1) ⊓ (F (some 2) ⊓ F (some 3))))

theorem mem_productFiveOpen (F : P1Slot → X.Opens) (x : X) :
    x ∈ productFiveOpen F ↔ ∀ j, x ∈ F j := by
  change (x ∈ F none ∧ x ∈ F (some 0) ∧ x ∈ F (some 1) ∧ x ∈ F (some 2) ∧ x ∈ F (some 3)) ↔ _
  constructor
  · intro h j
    cases j with
    | none => exact h.1
    | some j =>
      fin_cases j
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2
  · intro h
    exact ⟨h none, h (some 0), h (some 1), h (some 2), h (some 3)⟩

def productTestOpen (a : RawOriginalProjectiveFrame) : X.Opens :=
  productFiveOpen (fun j => f j ⁻¹ᵁ (lineInclude (HROriginalWireBase.Raw K) (frameMarks a j)).opensRange)

theorem productTestOpen_mem (a : RawOriginalProjectiveFrame) (x : X) :
    x ∈ productTestOpen K f a ↔ ∀ j, (f j).base x ∈
      Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks a j)).base :=
  mem_productFiveOpen _ x

theorem productTestOpen_covers (x : X) :
    ∃ (a : RawOriginalProjectiveFrame) (y : (productTestOpen K f a : Scheme.{u})),
      (productTestOpen K f a).ι.base y = x := by
  classical
  have hx : ∀ j, ∃ (b : Bool) (y : lineAffine (HROriginalWireBase.Raw K)),
      (lineInclude (HROriginalWireBase.Raw K) b).base y = (f j).base x :=
    fun j => lineChart_cover (HROriginalWireBase.Raw K) ((f j).base x)
  choose b y hy using hx
  let a : RawOriginalProjectiveFrame := ⟨b none, fun j => b (some j)⟩
  have ha : x ∈ productTestOpen K f a := by
    apply (productTestOpen_mem K f a x).mpr
    intro j
    cases j with
    | none => exact ⟨y none, hy none⟩
    | some j => exact ⟨y (some j), hy (some j)⟩
  have h : x ∈ Set.range (productTestOpen K f a).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact ha
  obtain ⟨z, hz⟩ := h
  exact ⟨a, z, hz⟩

def productTestCover : Scheme.OpenCover.{0} X :=
  Scheme.Cover.mkOfCovers RawOriginalProjectiveFrame
    (fun a => (productTestOpen K f a : Scheme.{u})) (fun a => (productTestOpen K f a).ι)
    (productTestOpen_covers K f) (fun _ => inferInstance)

theorem productTestOpen_coord_range (a : RawOriginalProjectiveFrame) (j : P1Slot) :
    Set.range ((productTestOpen K f a).ι ≫ f j).base ⊆
      Set.range (lineInclude (HROriginalWireBase.Raw K) (frameMarks a j)).base := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.comp_base_apply]
  have h : (productTestOpen K f a).ι.base z ∈ productTestOpen K f a := by
    have hz : (productTestOpen K f a).ι.base z ∈ Set.range (productTestOpen K f a).ι.base := ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι] at hz
    exact hz
  exact (productTestOpen_mem K f a _).mp h j

def productTestCoord (a : RawOriginalProjectiveFrame) (j : P1Slot) :
    (productTestOpen K f a : Scheme.{u}) ⟶ lineAffine (HROriginalWireBase.Raw K) :=
  IsOpenImmersion.lift (lineInclude (HROriginalWireBase.Raw K) (frameMarks a j))
    ((productTestOpen K f a).ι ≫ f j) (productTestOpen_coord_range K f a j)

theorem productTestCoord_reads (a : RawOriginalProjectiveFrame) (j : P1Slot) :
    productTestCoord K f a j ≫ lineInclude (HROriginalWireBase.Raw K) (frameMarks a j) =
      (productTestOpen K f a).ι ≫ f j :=
  IsOpenImmersion.lift_fac _ _ _

#print axioms productTestOpen_mem
#print axioms productTestOpen_covers
#print axioms productTestCoord_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
