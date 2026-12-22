import HigherReconstruction.HHBarCharBiActualNormalizedWordEnvelope

/-! Linear maps on the original homogeneous top carrier can be compared
on the signed normalized atoms, before either map is known to come from a
balanced cochain. This is the basis reduction for the two action squares. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalWeights

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

theorem actualTopWordValues_ext_normalizedAtoms (n : ℕ) (q : ℤ)
    {T : Type*} [AddCommGroup T] [Module k T]
    {L R : (actualTopLengthComplex D n).X q →ₗ[k] T}
    (agree : ∀ (a c : A) (w : List A) (hw : w.length=n)
        (e : (g a+1)+degree g w+(g c+1)=q),
      let x : (actualTopLengthComplex D n).X q := e ▸ actualNormalizedAtomTopCell D n a c w hw
      L x = R x) :
    L=R := by
  apply actualTopWordValues_ext
  intro i
  obtain ⟨a,w,c,hw,hn,hd⟩ := actualTopWordPieces i
  subst q
  let j := actualNormalizedAtomIndex g n a c w hn
  have hij : i=j := Subtype.ext (congrArg FreeMonoid.ofList hw.symm)
  let σ : k := koszulSign k (g c+1)
  have hsign : L (σ • actualTopBasisWord j) = R (σ • actualTopBasisWord j) :=
    agree a c w hn rfl
  have hlin : σ • L (actualTopBasisWord j) = σ • R (actualTopBasisWord j) :=
    (map_smul L σ (actualTopBasisWord j)).symm.trans (hsign.trans (map_smul R σ (actualTopBasisWord j)))
  have hs : σ*σ=1 := by dsimp only [σ]; unfold koszulSign; split <;> simp
  have hh := congrArg (fun z : T => σ • z) hlin
  rw [hij]
  simpa only [smul_smul,hs,one_smul] using hh

#print axioms actualTopWordValues_ext_normalizedAtoms
end HigherReconstruction.Characteristic.DiagonalBar
