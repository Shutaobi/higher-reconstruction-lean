import HigherReconstruction.DiagonalBRTVActualWordRightRoofInputs31

/-! Read the same zero-word quotient class after an actual native post-clear. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
open DiagonalTower.NativeRightRoof
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

theorem actualWordHZero_postClearClassRead31 {A B C : BoundedCoh R}
    (z : ↥(LinearMap.ker (wordD31 k K (A:=A) (B:=B) 0)))
    (s : B ⟶ C) (f : A ⟶ C) (u : Word k K A C (-1))
    (he : nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val 0 z.val =
      zeroWord k K (ofChain (A:=A) (B:=C) f).val + wordBoundaryRaw0_31 k K A C u) :
    wordHZeroComp31 k K A B C
      ((wordHZeroChainFunctor31 k K).map s) (wordHZeroClass31 k K A B z) =
      (wordHZeroChainFunctor31 k K).map f := by
  let s₀ := ofChain (A:=B) (B:=C) s
  let f₀ := ofChain (A:=A) (B:=C) f
  let a := wordZeroCycle31 k K s₀.val s₀.property
  let b := wordZeroCycle31 k K f₀.val f₀.property
  let l := wordCycleComp0_31 k K A B C a z
  change wordHZeroComp31 k K A B C (wordHZeroClass31 k K B C a)
      (wordHZeroClass31 k K A B z) = wordHZeroClass31 k K A C b
  rw [wordHZeroComp31_class]
  change wordHZeroClass31 k K A C l = wordHZeroClass31 k K A C b
  have hb : (l-b) = wordBoundaryInCycles0_31 k K A C u := by
    apply Subtype.ext
    change wordComp0_31 k K A B C (zeroWord k K s₀.val) z.val - zeroWord k K f₀.val =
      wordBoundaryRaw0_31 k K A C u
    have h : wordComp0_31 k K A B C (zeroWord k K s₀.val) z.val =
        zeroWord k K f₀.val + wordBoundaryRaw0_31 k K A C u := he
    rw [h]
    abel
  have hmem : l-b ∈ wordBoundaries0_31 k K A C := ⟨u,hb.symm⟩
  have hz : wordHZeroClass31 k K A C (l-b) = 0 :=
    (Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K A C)).mpr hmem
  change (wordBoundaries0_31 k K A C).mkQ (l-b) = 0 at hz
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

#print axioms actualWordHZero_postClearClassRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
