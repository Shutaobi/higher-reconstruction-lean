import HigherReconstruction.DiagonalBRTVNativeSingleDegreeStalkIso31
import HigherReconstruction.DiagonalBRTVNativeBoundedCohTopReduction31
import HigherReconstruction.DiagonalBRTVNativeDoubleRoof31

/-! Iterate the honest top-degree step in the same second localization
and finish with the literal one-degree stalk iso. This only yields a
shifted coherent stalk. It does not remove that shift or give an MCM
representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem actualNativeBoundedCoh_windowShiftedStalk31 (l : ℤ) (n : ℕ) (B : BoundedCoh R)
    (hlo : ∀ i : ℤ, i < l → Subsingleton (B.cochain.X i))
    (hgt : ∀ i : ℤ, l + (n : ℤ) < i → Subsingleton (B.cochain.X i)) :
    ∃ M : Coh R, Nonempty (
      (qPerf31 R).obj ((qAc R).obj B) ≅
        (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) (-l)))) := by
  induction n generalizing B with
  | zero =>
    have hB (i : ℤ) (hi : i ≠ l) : Subsingleton (B.cochain.X i) := by
      by_cases h : i < l
      · exact hlo i h
      · exact hgt i (by omega)
    let e := actualNativeSingleDegreeStalkIso31 B l hB
    exact ⟨actualNativeSingleDegreeCoh31 B l, ⟨(qPerf31 R).mapIso ((qAc R).mapIso e)⟩⟩
  | succ n ih =>
    let a : ℤ := l + (n : ℤ)
    have hla : l ≤ a := by dsimp [a]; omega
    have htop (i : ℤ) (hi : a+1 < i) : Subsingleton (B.cochain.X i) := by
      apply hgt i
      dsimp [a] at hi
      omega
    obtain ⟨C,hCl,hCa,⟨e⟩⟩ := actualNativeBoundedCoh_topReduction31 B hla hlo htop
    obtain ⟨M,⟨d⟩⟩ := ih C hCl hCa
    exact ⟨M,⟨e ≪≫ d⟩⟩

theorem actualNativeBoundedCoh_shiftedStalk31 (B : BoundedCoh R) :
    ∃ (M : Coh R) (r : ℤ), Nonempty (
      (qPerf31 R).obj ((qAc R).obj B) ≅
        (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) r))) := by
  let l := min B.lower B.upper
  let n := (B.upper-l).toNat
  have hl : l ≤ B.lower := min_le_left _ _
  have hu : l ≤ B.upper := min_le_right _ _
  have hd : 0 ≤ B.upper-l := by omega
  have hn : (n : ℤ) = B.upper-l := Int.toNat_of_nonneg hd
  have hlo (i : ℤ) (hi : i < l) : Subsingleton (B.cochain.X i) :=
    B.outside i (Or.inl (lt_of_lt_of_le hi hl))
  have hgt (i : ℤ) (hi : l + (n : ℤ) < i) : Subsingleton (B.cochain.X i) :=
    B.outside i (Or.inr (by omega))
  obtain ⟨M,hM⟩ := actualNativeBoundedCoh_windowShiftedStalk31 l n B hlo hgt
  exact ⟨M,-l,hM⟩

theorem actualNativeSecondDerived_shiftedStalk31 (X : SecondDerived31 R) :
    ∃ (M : Coh R) (r : ℤ), Nonempty
      (X ≅ (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) r))) := by
  obtain ⟨B,rfl⟩ := (NativeDoubleRoof.objects31 R).surjective X
  exact actualNativeBoundedCoh_shiftedStalk31 B

#print axioms actualNativeBoundedCoh_windowShiftedStalk31
#print axioms actualNativeBoundedCoh_shiftedStalk31
#print axioms actualNativeSecondDerived_shiftedStalk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
