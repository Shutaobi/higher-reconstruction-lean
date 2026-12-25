import HigherReconstruction.PaperJoins.Sec085ActualRawHomMapFromHomogeneousDecomposition
import HigherReconstruction.HHPeriodDGMap

/- Recover the original H* map on *total* Hom from the actual chain
map.  Values on arbitrary inhomogeneous arrows are forced. The new map
is not supplied as a functor/roof and does not have a free triangle field. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.HHBarMap.DGSide
universe u v w
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D] {f : O → U}
  (A : DG k C) (L : DG k D) (t : Chains.Map A.chain L.chain f)
  (span : ∀ X Y, DirectSum.IsInternal (C.space k X Y))

def actualHStarRowOfOriginalChain85 (X Y : O) (n : ℤ) :
    C.space k X Y n →ₗ[k] D.space k (f X) (f Y) n :=
  (L.cohom (f X) (f Y) n).toLinearMap.comp
    ((t.onH X Y n).comp (A.cohom X Y n).symm.toLinearMap)

def actualHStarTotalOfOriginalChain85 (X Y : O) :
    C.Hom X Y →ₗ[k] D.Hom (f X) (f Y) :=
  actualFoldHomogeneousChainMaps85 (C.space k X Y) (span X Y)
    (fun n => (D.space k (f X) (f Y) n).subtype.comp (actualHStarRowOfOriginalChain85 A L t X Y n))

theorem actualHStarTotalOnClass85 (X Y : O) (n : ℤ) (h : A.chain.H X Y n) :
    actualHStarTotalOfOriginalChain85 A L t span X Y (A.cohom X Y n h).val =
      (L.cohom (f X) (f Y) n (t.onH X Y n h)).val := by
  calc
    _ = (actualHStarRowOfOriginalChain85 A L t X Y n (A.cohom X Y n h)).val :=
      actualFoldHomogeneousChainMapsOnSummand85 (C.space k X Y) (span X Y)
        (fun j => (D.space k (f X) (f Y) j).subtype.comp (actualHStarRowOfOriginalChain85 A L t X Y j))
        n (A.cohom X Y n h)
    _ = _ := by
      change (L.cohom (f X) (f Y) n (t.onH X Y n ((A.cohom X Y n).symm (A.cohom X Y n h)))).val = _
      rw [LinearEquiv.symm_apply_apply]

theorem actualHStarTotalOnUnit85 (X : O) :
    actualHStarTotalOfOriginalChain85 A L t span X X (C.one X) = D.one (f X) := by
  have h : t.cycles X X 0 (A.chain.one X) = L.chain.one (f X) :=
    Subtype.ext (t.raw.one X)
  calc
    _ = actualHStarTotalOfOriginalChain85 A L t span X X
        (A.cohom X X 0 (A.chain.cls X X 0 (A.chain.one X))).val :=
      congrArg _ (A.one X).symm
    _ = (L.cohom (f X) (f X) 0 (L.chain.cls (f X) (f X) 0 (t.cycles X X 0 (A.chain.one X)))).val :=
      actualHStarTotalOnClass85 A L t span X X 0 _
    _ = _ := by rw [h]; exact L.one (f X)

theorem actualHStarTotalOnCycleProduct85 {X Y Z : O} {i j : ℤ}
    (a : A.chain.Cy X Y i) (b : A.chain.Cy Y Z j) :
    actualHStarTotalOfOriginalChain85 A L t span X Z
      (C.mul (A.cohom X Y i (A.chain.cls X Y i a)).val
        (A.cohom Y Z j (A.chain.cls Y Z j b)).val) =
    D.mul (actualHStarTotalOfOriginalChain85 A L t span X Y (A.cohom X Y i (A.chain.cls X Y i a)).val)
      (actualHStarTotalOfOriginalChain85 A L t span Y Z (A.cohom Y Z j (A.chain.cls Y Z j b)).val) := by
  have h : t.cycles X Z (i+j) (A.chain.mul a b) =
      L.chain.mul (t.cycles X Y i a) (t.cycles Y Z j b) := Subtype.ext (t.raw.mul a.val b.val)
  calc
    _ = actualHStarTotalOfOriginalChain85 A L t span X Z
        (A.cohom X Z (i+j) (A.chain.cls X Z (i+j) (A.chain.mul a b))).val :=
      congrArg _ (A.mul a b).symm
    _ = (L.cohom (f X) (f Z) (i+j) (L.chain.cls (f X) (f Z) (i+j)
        (t.cycles X Z (i+j) (A.chain.mul a b)))).val :=
      actualHStarTotalOnClass85 A L t span X Z (i+j) _
    _ = D.mul (L.cohom (f X) (f Y) i (t.onH X Y i (A.chain.cls X Y i a))).val
        (L.cohom (f Y) (f Z) j (t.onH Y Z j (A.chain.cls Y Z j b))).val := by
      rw [h]
      exact L.mul (t.cycles X Y i a) (t.cycles Y Z j b)
    _ = _ := congrArg₂ (fun x y => D.mul x y)
      (actualHStarTotalOnClass85 A L t span X Y i _).symm
      (actualHStarTotalOnClass85 A L t span Y Z j _).symm

#print axioms actualHStarTotalOnClass85
#print axioms actualHStarTotalOnUnit85
#print axioms actualHStarTotalOnCycleProduct85
end HigherReconstruction.Periodic.Cat
end