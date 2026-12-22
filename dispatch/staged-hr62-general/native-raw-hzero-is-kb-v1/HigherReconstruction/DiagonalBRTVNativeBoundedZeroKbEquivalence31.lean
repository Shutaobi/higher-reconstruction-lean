import HigherReconstruction.DiagonalBRTVNativeBoundedZeroHZeroFunctor31
import Mathlib.CategoryTheory.Equivalence

/-! Identify the actual native K^b with the H⁰ of the raw bounded
prequotient table. The comparison is the identity on labels and on
every ordinary degree-zero representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
open BoundedCoh.NativeHomotopy (Kbounded homotopyRel chainToKb chainToKb_map_eq_iff)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
local notation "T" => nativeBoundedZeroTable31 k K

def nativeKbToBoundedZeroHZero31 : Kbounded R ⥤ Table.OriginalHZeroObj31 T :=
  CategoryTheory.Quotient.lift (homotopyRel R) (nativeBoundedZeroHZeroFromChain31 k K)
    (fun _ _ f g h => (nativeBoundedZeroHZero_eq_iff31 k K f g).mpr h)

theorem nativeKbToBoundedZeroHZero31_map {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeKbToBoundedZeroHZero31 k K).map ((chainToKb R).map f) =
      (nativeBoundedZeroHZeroFromChain31 k K).map f := rfl

instance nativeKbToBoundedZeroHZeroFull31 : (nativeKbToBoundedZeroHZero31 k K).Full where
  map_surjective {X Y} a := by
    cases X with
    | mk A =>
      cases Y with
      | mk B =>
        obtain ⟨f,hf⟩ := nativeBoundedZeroHZero_chain_surj31 k K (A:=A) (B:=B) a
        exact ⟨(chainToKb R).map f,(nativeKbToBoundedZeroHZero31_map k K f).trans hf⟩

instance nativeKbToBoundedZeroHZeroFaithful31 : (nativeKbToBoundedZeroHZero31 k K).Faithful where
  map_injective {X Y} := by
    cases X with
    | mk A =>
      cases Y with
      | mk B =>
        intro a b h
        obtain ⟨f,rfl⟩ := (chainToKb R).map_surjective a
        obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective b
        apply (chainToKb_map_eq_iff f g).mpr
        apply (nativeBoundedZeroHZero_eq_iff31 k K f g).mp
        exact h

instance nativeKbToBoundedZeroHZeroEssSurj31 : (nativeKbToBoundedZeroHZero31 k K).EssSurj where
  mem_essImage A := ⟨(chainToKb R).obj A.val,⟨Iso.refl A⟩⟩

instance nativeKbToBoundedZeroHZeroIsEquivalence31 : (nativeKbToBoundedZeroHZero31 k K).IsEquivalence where

def nativeKbBoundedZeroHZeroEquivalence31 : Kbounded R ≌ Table.OriginalHZeroObj31 T :=
  (nativeKbToBoundedZeroHZero31 k K).asEquivalence

#print axioms nativeKbToBoundedZeroHZero31_map
#print axioms nativeKbBoundedZeroHZeroEquivalence31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
