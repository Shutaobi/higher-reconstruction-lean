import D5ActualModuleSelfExtensionSplitSectionNaturality
import D5ActualChartFreeRetractViaPairedSectionsIsFree

/-! A restriction-compatible right inverse of the actual quotient
on subopens of W, together with the original endpoint frame,
gives a same-window frame of the actual middle of S. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
open AlgebraicGeometry CategoryTheory Opposite
universe u v

variable {X : Scheme.{u}} {U : X.Modules} (S : NativeActualModuleSelfExtension U)
variable {W : X.Opens} {I : Type v} (P : NativeActualChartFreeRetract U W I)
variable (s : ∀ (V : X.Opens), V ≤ W → chartSections V U →ₗ[chartRing V] chartSections V S.middle)
variable (q : ∀ V h (x : chartSections V U), S.quotient.val.app (op V) (s V h x) = x)
variable (i : ∀ V, Function.Injective (fun x : chartSections V U => S.inclusion.val.app (op V) x))
variable (n : ∀ A B (hA : A ≤ W) (hB : B ≤ A) (x : chartSections A U),
  nativeActualSectionsRestriction A B hB S.middle (s A hA x) =
    s B (hB.trans hA) (nativeActualSectionsRestriction A B hB U x))

local notation "e" => fun V h => sectionSplitEquiv S V (s V h) (q V h) (i V)
local notation "fwd" => fun {A B} hA hB z =>
  sectionSplitEquiv_natural S hB (s A hA) (s B (hB.trans hA)) (q A hA)
    (q B (hB.trans hA)) (i A) (i B) (n A B hA hB) z
local notation "rev" => fun {A B} hA hB z =>
  sectionSplitEquiv_symm_natural S hB (s A hA) (s B (hB.trans hA)) (q A hA)
    (q B (hB.trans hA)) (i A) (i B) (n A B hA hB) z

def frameViaSectionSplitting : NativeActualChartFreeRetract S.middle W (I ⊕ I) :=
  nativeActualChartFreeRetractViaPairedSections P e fwd rev

theorem frameViaSectionSplitting_isFree
    (free : ∀ (V : X.Opens) (h : V ≤ W) (x : I → chartRing V),
      P.inclusion V h (P.projection V h x) = x)
    (V : X.Opens) (h : V ≤ W) (x : I ⊕ I → chartRing V) :
    let F := frameViaSectionSplitting S P s q i n
    F.inclusion V h (F.projection V h x) = x :=
  nativeActualChartFreeRetractViaPairedSections_isFree P e fwd rev free V h x

#print axioms frameViaSectionSplitting
#print axioms frameViaSectionSplitting_isFree
end HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
end
