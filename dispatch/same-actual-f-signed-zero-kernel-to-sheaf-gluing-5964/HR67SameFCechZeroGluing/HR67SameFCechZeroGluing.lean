import HigherReconstruction.HR67SameFCechZeroOverlap
import D5ActualModuleSectionsGluing

/-! Exact degree-zero augmentation of the actual signed Čech complex
for the prescribed cover and sheaf. For the structure module its
domain is the actual ring of global sections viewed linearly over
the actual contraction. No positive-degree vanishing is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens) (T : X.Modules)

local notation "face₀" => HigherReconstruction.D5Contact.Formal.Geometry.Cech.face

def nativeSameFCechGlobalRestriction :
    letI : Module R (chartSections (⊤ : X.Opens) T) := nativeSameFSectionsModule f ⊤ T
    letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
    chartSections (⊤ : X.Opens) T →ₗ[R] Slots (NativeSameFSectionSlot U T) 0 := by
  letI : Module R (chartSections (⊤ : X.Opens) T) := nativeSameFSectionsModule f ⊤ T
  letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
  exact augmentation (B := R) (E := NativeSameFSectionSlot U T)
    (fun s => nativeSameFSectionsRestriction f ⊤ (nativeActualCechZeroOpen U s) le_top T)

theorem nativeSameFCechGlobalRestriction_apply
    (x : chartSections (⊤ : X.Opens) T) (s : Intersection m 0) :
    nativeSameFCechGlobalRestriction f U T x s =
      nativeActualSectionsRestriction ⊤ (nativeActualCechZeroOpen U s) le_top T x := rfl

theorem nativeSameFCechGlobalRestriction_closed (x : chartSections (⊤ : X.Opens) T) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
    delta (nativeSameFCechSectionRestrictions f U T).asStrict.edges 0
      (nativeSameFCechGlobalRestriction f U T x) = 0 := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
  let D := nativeSameFCechSectionRestrictions f U T
  apply (deltaZero_iff_equalActualFaces D.asStrict.edges (nativeSameFCechGlobalRestriction f U T x)).mpr
  intro q i j
  let W := nativeAtlasFiniteIntersection U q.val
  have reads (k : Face q.val) :
      D.asStrict.edges q.val k (nativeSameFCechGlobalRestriction f U T x (face₀ q k)) =
        nativeActualSectionsRestriction ⊤ W le_top T x := by
    let Vk := nativeActualCechZeroOpen U (face₀ q k)
    let h : W ≤ Vk := nativeAtlasFiniteIntersection_subset U (Finset.erase_subset k.val q.val)
    calc
      _ = nativeActualSectionsRestriction Vk W h T
          (nativeSameFCechGlobalRestriction f U T x (face₀ q k)) :=
        nativeSameFCechZeroFace_read f U T (nativeSameFCechGlobalRestriction f U T x) q k
      _ = _ := by
        rw [nativeSameFCechGlobalRestriction_apply]
        exact (nativeActualSectionsRestriction_comp_apply ⊤ Vk W le_top h T x).symm
  exact (reads i).trans (reads j).symm

theorem nativeSameFCechGlobalRestriction_exact
    (cover : (⨆ i, U i) = ⊤) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
    Function.Injective (nativeSameFCechGlobalRestriction f U T) ∧
      Function.Exact (nativeSameFCechGlobalRestriction f U T)
        (delta (nativeSameFCechSectionRestrictions f U T).asStrict.edges 0) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
  let V := nativeActualCechZeroOpen U
  have hV : (⊤ : X.Opens) ≤ ⨆ s, V s := le_of_eq (nativeActualCechZeroOpen_cover U cover).symm
  constructor
  · intro x y hxy
    refine nativeActualModuleSections_eq_of_restrictions T V ⊤ (fun _ => le_top) hV x y ?_
    intro s
    exact congrFun hxy s
  · intro v
    constructor
    · intro hz
      obtain ⟨x, hx, _⟩ := nativeActualModuleSections_glue_unique T V ⊤ (fun _ => le_top) hV v
        (nativeSameFCechZeroOverlap f U T v hz)
      exact ⟨x, funext hx⟩
    · rintro ⟨x, rfl⟩
      exact nativeSameFCechGlobalRestriction_closed f U T x

#print axioms nativeSameFCechGlobalRestriction_apply
#print axioms nativeSameFCechGlobalRestriction_closed
#print axioms nativeSameFCechGlobalRestriction_exact
end HigherReconstruction.D5ActualAffine
end
