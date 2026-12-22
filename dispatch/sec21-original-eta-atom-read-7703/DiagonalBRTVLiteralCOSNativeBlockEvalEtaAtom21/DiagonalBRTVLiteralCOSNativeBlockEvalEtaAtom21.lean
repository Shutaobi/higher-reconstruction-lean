import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalMorphism21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaChain21

/-! The exact native morphism reads the actual original eta atom by
the target's own coordinate code, with the same integer tag and no
replacement of either source or target. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem nativeBlockEvalMorphism_etaAtom21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (n : ℤ) (i : J n) :
    (nativeBlockEvalMorphism21 Z j T st).f.app n
      ((normalizedCobEta21 (⟨0,j⟩ : Sigma J) st).app n (atom (k:=k) n i)) =
        singletonBlockValue21 Z T n i := by
  let u : Sigma J := ⟨0,j⟩
  let x : (normalizedCobDGA21 u st).c.X n := (normalizedCobEta21 u st).app n (atom (k:=k) n i)
  let v := nativeBlockEval21 Z j T
  let q := normalizedCobDGARead21 u st n
  let b : NonemptyBlock21 J := ⟨[⟨n,i⟩],by simp⟩
  have hx : q x = projectedCobOneBlock21 (k:=k) u [⟨n,i⟩] :=
    normalizedCobEta_atom21 u st n i
  have hread : q x = normalizedBlock21 (k:=k) u b :=
    hx.trans (projectedCobOneBlock_nonempty21 u [⟨n,i⟩] b.property)
  apply cornerTag_injective21 Y n
  calc
    _ = cornerTag21 Y n (nativeBlockEvalPiece21 Z j T st n x) :=
      congrArg (cornerTag21 Y n) (nativeBlockEvalMorphism_app21 Z j T st n x)
    _ = v (q x) := nativeBlockEvalPiece_tag21 Z j T st n x
    _ = v (normalizedBlock21 (k:=k) u b) := congrArg v hread
    _ = _ := nativeBlockEval_onSingleton21 Z j T n i

theorem nativeBlockEvalMorphism_etaAtom_put21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (n : ℤ) (i : J n) :
    Z.put n ((nativeBlockEvalMorphism21 Z j T st).f.app n
      ((normalizedCobEta21 (⟨0,j⟩ : Sigma J) st).app n (atom (k:=k) n i))) =
        f [⟨n,i⟩] :=
  (congrArg (Z.put n) (nativeBlockEvalMorphism_etaAtom21 Z j T st n i)).trans
    (put_singletonBlockValue21 Z T n i)

#print axioms nativeBlockEvalMorphism_etaAtom21
#print axioms nativeBlockEvalMorphism_etaAtom_put21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
