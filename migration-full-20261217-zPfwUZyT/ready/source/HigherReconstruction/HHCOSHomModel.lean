import HigherReconstruction.HHCOSHomRaw
import HigherReconstruction.HHBarCharSquare

/-! # From a nonpositive augmented dg algebra to the exact suspended DGSide model -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
universe u
variable {k : Type u} [Field k] {X : AlgebraDG k}

namespace HomBasis
variable (B : HomBasis X)
variable {R : Type u} [Ring R] [Algebra k R] (p : Augmentation X R)
open HHBarMap.DGSide


def model : Model k B.I R where
  g := B.g
  u := B.u₀
  m := B.raw.m
  proj := p.π.toLinearMap.comp B.ev.toLinearMap
  nonpos := B.nonpos p.nonpos
  grade w _ := B.raw.grade w
  unitGrade := B.unitGrade
  unitUnary := B.unitUnary
  unitLeft := B.unitLeft
  unitRight := B.unitRight
  unitHigher w _ := B.raw.higher w
  projUnit := (congrArg p.π B.one_ev).trans (map_one _)
  projGrade i ng := by
    change p.π (B.ev (Finsupp.single i 1)) = 0
    rw [B.ev_single]
    exact p.lower (by omega : B.g i + 1 ≠ 0) (B.grade i)
  projUnary i := by
    change p.π (B.ev (B.raw.m [i])) = 0
    rw [B.unary,map_neg,p.d,neg_zero]
  projPair i j hi _ := by
    change p.π (B.ev (B.raw.m [i,j])) =
      -(p.π (B.ev (Finsupp.single i 1)) * p.π (B.ev (Finsupp.single j 1)))
    rw [B.binary,hi,koszulSign,if_neg (by decide),neg_smul,one_smul,map_neg,map_mul]
  square := B.raw.square

def presentation : DGSide (B.model p) X.T where
  unsuspend := B.ev
  π := p.π
  proj _ := rfl
  one := B.one_ev
  binary := B.binary
  higher := B.raw.higher

theorem unary_d : (B.model p).d₁ = -B.d := by
  apply HHBarMap.ext_letter
  intro i
  rw [Model.d₁,HHBarMap.unary_single]
  rfl

theorem dQ_eq : (B.presentation p).dQ = X.d := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (B.presentation p).unsuspend.surjective x
  rw [DGSide.dQ_apply,unary_d,LinearMap.neg_apply,map_neg,neg_neg]
  exact B.ev_d _

theorem weight_eq (i : ℤ) : (B.presentation p).weight i = X.W i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change B.ev (Finsupp.single a 1) ∈ X.W i
    rw [B.ev_single,← ha]
    exact B.grade a
  · intro x hx
    have mem := (B.presentation p).weight_vec (B.b.repr x) i (B.support hx)
    change B.b.repr.symm (B.b.repr x) ∈ _ at mem
    rw [LinearEquiv.symm_apply_apply] at mem
    exact mem

def strict : StrictDG (B.presentation p).weight (B.presentation p).dQ X.W X.d where
  alg := AlgHom.id _ _
  grade := fun {i _} h => (B.weight_eq p i).le h
  chain := fun x => DFunLike.congr_fun (B.dQ_eq p) x

def back : StrictDG X.W X.d (B.presentation p).weight (B.presentation p).dQ where
  alg := AlgHom.id _ _
  grade := fun {i _} h => (B.weight_eq p i).ge h
  chain := fun x => (DFunLike.congr_fun (B.dQ_eq p) x).symm

theorem qi : (B.strict p).QuasiIso := by
  have l : (B.strict p).thenMap (B.back p) =
      StrictDG.ident (B.presentation p).weight (B.presentation p).dQ :=
    StrictDG.ext (fun _ => rfl)
  have r : (B.back p).thenMap (B.strict p) = StrictDG.ident X.W X.d :=
    StrictDG.ext (fun _ => rfl)
  intro i
  constructor
  · have e : Function.LeftInverse ((B.back p).onH i) ((B.strict p).onH i) := by
      intro x
      rw [← StrictDG.thenMap_H,l,StrictDG.ident_H]
    exact e.injective
  · have e : Function.RightInverse ((B.back p).onH i) ((B.strict p).onH i) := by
      intro x
      rw [← StrictDG.thenMap_H,r,StrictDG.ident_H]
    exact e.surjective

def edge : Edge (side (B.presentation p)) X := ⟨B.strict p,B.qi p⟩

def tag (label : H X 0 → R)
    (code : ∀ x : At.cycles X.W X.d 0, label ((At.boundaries X.W X.d 0).mkQ x) = p.π x.val) :
    Tagged (X:=X) (B.presentation p) label where
  edge := B.edge p
  atZero := by
    intro z
    obtain ⟨x,rfl⟩ := (At.boundaries (B.presentation p).weight (B.presentation p).dQ 0).mkQ_surjective z
    exact (code ((B.strict p).cycles 0 x)).trans (project_mk _ x).symm

#print axioms model
#print axioms weight_eq
#print axioms dQ_eq
#print axioms edge
#print axioms tag
end HomBasis
end HigherReconstruction.HHPrimitive.COS

