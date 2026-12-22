import Mathlib.LinearAlgebra.Quotient.Basic
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorPair21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSquare21

/-! Quotient the actual normalized cobar complex by the range of its
original singleton map. The chosen two-letter states and their
differentials are in this very same quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobSingletonSpan21 (k : Type) [Field k] (u : Sigma J) :
    Submodule k (NormalizedBlockAlgebra21 k u) :=
  LinearMap.range (normalizedCobEtaLinear21 k u)

abbrev normalizedCobAfterSingleton21 (k : Type) [Field k] (u : Sigma J) :=
  NormalizedBlockAlgebra21 k u ⧸ normalizedCobSingletonSpan21 k u

abbrev normalizedCobAfterSingletonMk21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u →ₗ[k] normalizedCobAfterSingleton21 k u :=
  (normalizedCobSingletonSpan21 k u).mkQ

theorem normalizedCobAfterSingletonMk_eta21 (x : Letters k (Sigma J)) :
    normalizedCobAfterSingletonMk21 k u (normalizedCobEtaLinear21 k u x) = 0 :=
  (Submodule.Quotient.mk_eq_zero (normalizedCobSingletonSpan21 k u)).mpr ⟨x,rfl⟩

theorem normalizedCobSingletonSpan_closed21 (st : StrictMinimal (susp J) u m)
    {x : NormalizedBlockAlgebra21 k u} (hx : x ∈ normalizedCobSingletonSpan21 k u) :
    normalizedCobDifferential21 u st x = 0 := by
  obtain ⟨v,rfl⟩ := hx
  exact LinearMap.congr_fun (normalizedCobEtaLinear_closed21 u st) v

def normalizedCobAfterSingletonD21 (st : StrictMinimal (susp J) u m) :
    normalizedCobAfterSingleton21 k u →ₗ[k] normalizedCobAfterSingleton21 k u :=
  (normalizedCobSingletonSpan21 k u).liftQ
    ((normalizedCobAfterSingletonMk21 k u).comp (normalizedCobDifferential21 u st)) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      change normalizedCobAfterSingletonMk21 k u (normalizedCobDifferential21 u st x) = 0
      rw [normalizedCobSingletonSpan_closed21 u st hx,map_zero])

theorem normalizedCobAfterSingletonD_mk21 (st : StrictMinimal (susp J) u m)
    (x : NormalizedBlockAlgebra21 k u) :
    normalizedCobAfterSingletonD21 u st (normalizedCobAfterSingletonMk21 k u x) =
      normalizedCobAfterSingletonMk21 k u (normalizedCobDifferential21 u st x) :=
  rfl

theorem normalizedCobAfterSingletonD_square21 (st : StrictMinimal (susp J) u m)
    (x : normalizedCobAfterSingleton21 k u) :
    normalizedCobAfterSingletonD21 u st (normalizedCobAfterSingletonD21 u st x) = 0 := by
  obtain ⟨z,rfl⟩ := (normalizedCobSingletonSpan21 k u).mkQ_surjective x
  simp only [normalizedCobAfterSingletonD_mk21,normalizedCobDifferential_square_apply21,map_zero]

def normalizedCobAfterSingletonUncut21 (k : Type) [Field k] (u a b : Sigma J) :
    normalizedCobAfterSingleton21 k u :=
  normalizedCobAfterSingletonMk21 k u (projectedCobOneBlock21 (k:=k) u [a,b])

def normalizedCobAfterSingletonCut21 (k : Type) [Field k] (u a b : Sigma J) :
    normalizedCobAfterSingleton21 k u :=
  normalizedCobAfterSingletonMk21 k u
    (projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b])

theorem normalizedCobAfterSingletonD_uncut21 (st : StrictMinimal (susp J) u m) (a b : Sigma J) :
    normalizedCobAfterSingletonD21 u st (normalizedCobAfterSingletonUncut21 k u a b) =
      koszulSign k (susp J a+1) • normalizedCobAfterSingletonCut21 k u a b := by
  unfold normalizedCobAfterSingletonUncut21 normalizedCobAfterSingletonCut21
  rw [normalizedCobAfterSingletonD_mk21,normalizedCobDifferential_twoLetter21,
    map_add,normalizedCobAfterSingletonMk_eta21,zero_add,map_smul]

theorem normalizedCobAfterSingletonD_cut21 (st : StrictMinimal (susp J) u m) (a b : Sigma J) :
    normalizedCobAfterSingletonD21 u st (normalizedCobAfterSingletonCut21 k u a b) = 0 := by
  unfold normalizedCobAfterSingletonCut21
  rw [normalizedCobAfterSingletonD_mk21,normalizedCobDifferential_cleanPairCut21,map_zero]

#print axioms normalizedCobAfterSingletonMk_eta21
#print axioms normalizedCobSingletonSpan_closed21
#print axioms normalizedCobAfterSingletonD_mk21
#print axioms normalizedCobAfterSingletonD_square21
#print axioms normalizedCobAfterSingletonD_uncut21
#print axioms normalizedCobAfterSingletonD_cut21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
