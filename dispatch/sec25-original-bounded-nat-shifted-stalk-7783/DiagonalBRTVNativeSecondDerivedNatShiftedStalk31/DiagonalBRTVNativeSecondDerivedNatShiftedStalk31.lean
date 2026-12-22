import HigherReconstruction.DiagonalBRTVNativeBoundedToShiftedStalk31

/-! Use a genuine nonpositive lower bound of the same bounded
representative, not an isomorphism induced by a shift on the quotient.
The terminal stalk of the already checked reduction then has a
nonnegative shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem actualNativeSecondDerived_natShiftedStalk31 (X : SecondDerived31 R) :
    ∃ (M : Coh R) (r : ℕ), Nonempty
      (X ≅ (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) (r : ℤ)))) := by
  obtain ⟨B,rfl⟩ := (NativeDoubleRoof.objects31 R).surjective X
  let l : ℤ := min 0 (min B.lower B.upper)
  let n := (B.upper-l).toNat
  have hle : l ≤ min B.lower B.upper := min_le_right _ _
  have hlo₀ : l ≤ B.lower := hle.trans (min_le_left _ _)
  have hup₀ : l ≤ B.upper := hle.trans (min_le_right _ _)
  have hl₀ : l ≤ 0 := min_le_left _ _
  have hd : 0 ≤ B.upper-l := by omega
  have hn : (n : ℤ) = B.upper-l := Int.toNat_of_nonneg hd
  have hlo (i : ℤ) (hi : i < l) : Subsingleton (B.cochain.X i) :=
    B.outside i (Or.inl (lt_of_lt_of_le hi hlo₀))
  have hgt (i : ℤ) (hi : l + (n : ℤ) < i) : Subsingleton (B.cochain.X i) :=
    B.outside i (Or.inr (by omega))
  obtain ⟨M,⟨e⟩⟩ := actualNativeBoundedCoh_windowShiftedStalk31 l n B hlo hgt
  let r := (-l).toNat
  have hr : (r : ℤ) = -l := Int.toNat_of_nonneg (by omega : 0 ≤ -l)
  let G : ℤ → SecondDerived31 R :=
    fun j => (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) j))
  exact ⟨M,r,⟨e ≪≫ eqToIso (congrArg G hr.symm)⟩⟩

#print axioms actualNativeSecondDerived_natShiftedStalk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
