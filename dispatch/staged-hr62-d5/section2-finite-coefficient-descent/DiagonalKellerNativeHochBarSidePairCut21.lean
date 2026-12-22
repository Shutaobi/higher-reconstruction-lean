import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21

/-! A view of each actual adjacent occurrence by its preceding
original shape and its remaining tail. The dependent index is
the already verified occurrence, not merely its target or degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe w
variable {S : Type w}

inductive NativeKellerSidePairCut21 {x : S} :
    {y : S} → {s : NativeHochShape31 S x y} → NativeKellerSidePairSite21 s → Type w where
  | located {a₀ a₁ a₂ y : S} (v : NativeHochShape31 S a₂ y)
      (s : NativeHochShape31 S x a₀) (p j : ℤ) :
      NativeKellerSidePairCut21 (nativeKellerSidePairAfter21 (a₁:=a₁) v s p j)

private def nativeKellerSidePairCutPrepend21 {x y z : S} {s : NativeHochShape31 S x y}
    (p : ℤ) {J : NativeKellerSidePairSite21 s} (V : NativeKellerSidePairCut21 J) :
    NativeKellerSidePairCut21 (NativeKellerSidePairSite21.tail (z:=z) p J) := by
  cases V with
  | located v w j g =>
    exact .located (.cons (z:=z) p v) w j g

def nativeKellerSidePairCut21 {x y : S} {s : NativeHochShape31 S x y}
    (J : NativeKellerSidePairSite21 s) : NativeKellerSidePairCut21 J := by
  induction J with
  | @head a₀ a₁ a₂ w p j =>
    exact .located (a₁:=a₁) (.nil a₂) w p j
  | @tail y z s p J ih =>
    exact nativeKellerSidePairCutPrepend21 (z:=z) p ih

def nativeKellerSidePairRank21 {x y : S} {s : NativeHochShape31 S x y}
    (J : NativeKellerSidePairSite21 s) : ℕ :=
  match J with
  | .head _ _ _ => 0
  | .tail _ J => nativeKellerSidePairRank21 J+1

theorem nativeKellerSidePairAfter_rank21 {x a₀ a₁ a₂ y : S}
    (v : NativeHochShape31 S a₂ y) (s : NativeHochShape31 S x a₀) (p j : ℤ) :
    nativeKellerSidePairRank21 (nativeKellerSidePairAfter21 (a₁:=a₁) v s p j) =
      nativeHochLength31 v := by
  induction v with
  | nil => rfl
  | cons _ _ ih => exact congrArg (·+1) ih

#print axioms nativeKellerSidePairCut21
#print axioms nativeKellerSidePairAfter_rank21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
