import HigherReconstruction.HHCOSTauCohomology
import HigherReconstruction.HHCOSPathMap

/-!
# Every strict dg quasi-isomorphism restricts to the good connective parts

In degrees ≤0 this follows by naturality of inclusion. In higher
degrees both truncated cohomology groups vanish, even when the original
algebras were not connective. No uniform bound on components occurs.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}


namespace Edge
variable (f : Edge X Y)

theorem piece {i : ℤ} {x : X.T} (h : x ∈ X.piece i) : f.f.alg x ∈ Y.piece i := by
  obtain ⟨u,v,w⟩ := X.piece_mem.mp h
  apply Y.piece_mem.mpr
  refine ⟨f.f.grade u,?_,?_⟩
  · intro hi
    rw [← f.f.chain,v hi,map_zero]
  · intro hi
    rw [w hi,map_zero]

theorem space : X.space ≤ Y.space.comap f.f.alg.toLinearMap := by
  apply iSup_le
  intro i x hx
  exact Y.piece_le i (f.piece hx)

def tauMap : StrictDG X.tau.W X.tau.d Y.tau.W Y.tau.d where
  alg := (f.f.alg.comp X.sub.val).codRestrict Y.sub (fun x => f.space x.property)
  grade := fun {i x} hx => f.piece (i:=i) (x:=x.val) hx
  chain := fun x => Subtype.ext (f.f.chain x.val)

theorem square : (f.tauMap.thenMap Y.incl) = X.incl.thenMap f.f := by
  apply StrictDG.ext
  intro x
  rfl

theorem tau_natural (i : ℤ) (x : H X.tau i) :
    Y.incl.onH i (f.tauMap.onH i x) = f.f.onH i (X.incl.onH i x) := by
  rw [← StrictDG.thenMap_H,f.square,StrictDG.thenMap_H]

theorem tau_quasi : f.tauMap.QuasiIso := by
  intro i
  rcases le_or_gt i 0 with hi|hi
  · have eq : ⇑(Y.incl.onH i) ∘ ⇑(f.tauMap.onH i) =
        ⇑(f.f.onH i) ∘ ⇑(X.incl.onH i) := funext (f.tau_natural i)
    apply (Function.Bijective.of_comp_iff' (Y.incl_bijective i hi) _).mp
    rw [eq]
    exact (f.qi i).comp (X.incl_bijective i hi)
  · exact bijective_subsingleton _ (X.tau.connective_of_nonpositive X.tau_nonpositive i hi)
      (Y.tau.connective_of_nonpositive Y.tau_nonpositive i hi)

def tau : Edge X.tau Y.tau := ⟨f.tauMap,f.tau_quasi⟩

theorem tau_equiv (i : ℤ) (hi : i ≤ 0) (x : H X i) :
    f.tau.equiv i ((X.inclEquiv i hi).symm x) =
      (Y.inclEquiv i hi).symm (f.equiv i x) := by
  apply (Y.inclEquiv i hi).injective
  rw [LinearEquiv.apply_symm_apply]
  refine (f.tau_natural i _).trans ?_
  exact congrArg (f.f.onH i) ((X.inclEquiv i hi).apply_symm_apply x)

end Edge

def Zigzag.tau (p : Zigzag X Y) : Zigzag X.tau Y.tau := p.map AlgebraDG.tau Edge.tau

theorem Zigzag.tau_equiv (p : Zigzag X Y) (i : ℤ) (hi : i ≤ 0) (x : H X i) :
    p.tau.equiv i ((X.inclEquiv i hi).symm x) =
      (Y.inclEquiv i hi).symm (p.equiv i x) :=
  Zigzag.map_natural AlgebraDG.tau Edge.tau i (fun X => (X.inclEquiv i hi).symm)
    (fun f x => f.tau_equiv i hi x) p x

end HigherReconstruction.HHPrimitive.COS
