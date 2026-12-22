import HigherReconstruction.DiagonalBRTVNativeKbRQuotientClass31

/-! Identify the actual native K^b Hom with the quotient of the same
closed rows by the same boundaries. Fullness of chainToKb supplies
representatives, and the read on every chain representative is fixed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

def actualNativeKbRHomRead31
    (a : (chainToKb R).obj A ⟶ (chainToKb R).obj B) : actualNativeKbRHomQuotient31 A B :=
  let h : ∃ f : A ⟶ B, (chainToKb R).map f = a :=
    (chainToKb R).map_surjective a
  actualNativeKbRClassOfChain31 (Classical.choose h)

theorem actualNativeKbRHomRead_map31 (f : A ⟶ B) :
    actualNativeKbRHomRead31 ((chainToKb R).map f) = actualNativeKbRClassOfChain31 f := by
  let h : ∃ g : A ⟶ B, (chainToKb R).map g = (chainToKb R).map f :=
    (chainToKb R).map_surjective ((chainToKb R).map f)
  exact (actualNativeKbRClassOfChain_eq_iff31 (Classical.choose h) f).mpr (Classical.choose_spec h)

theorem actualNativeKbRHomRead_bijective31 (A B : BoundedCoh R) :
    Function.Bijective (actualNativeKbRHomRead31 (A:=A) (B:=B)) := by
  constructor
  · intro a b h
    obtain ⟨f,rfl⟩ := (chainToKb R).map_surjective a
    obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective b
    exact (actualNativeKbRClassOfChain_eq_iff31 f g).mp
      ((actualNativeKbRHomRead_map31 f).symm.trans (h.trans (actualNativeKbRHomRead_map31 g)))
  · intro q
    obtain ⟨f,hf⟩ := actualNativeKbRClassOfChain_surj31 A B q
    exact ⟨(chainToKb R).map f, (actualNativeKbRHomRead_map31 f).trans hf⟩

def actualNativeKbRHomQuotientEquiv31 (A B : BoundedCoh R) :
    ((chainToKb R).obj A ⟶ (chainToKb R).obj B) ≃ actualNativeKbRHomQuotient31 A B :=
  Equiv.ofBijective _ (actualNativeKbRHomRead_bijective31 A B)

theorem actualNativeKbRHomQuotientEquiv_map31 (f : A ⟶ B) :
    actualNativeKbRHomQuotientEquiv31 A B ((chainToKb R).map f) =
      actualNativeKbRClassOfChain31 f :=
  actualNativeKbRHomRead_map31 f

#print axioms actualNativeKbRHomRead31
#print axioms actualNativeKbRHomRead_map31
#print axioms actualNativeKbRHomRead_bijective31
#print axioms actualNativeKbRHomQuotientEquiv31
#print axioms actualNativeKbRHomQuotientEquiv_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
