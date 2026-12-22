import HigherReconstruction.KHProduct
import HigherReconstruction.DiagonalBRTVShift

/-! The Laurent-endomorphism dg algebra is the end of the prescribed finite free factorization, in every degree. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ} {f : S}
  {i j l : ℤ}
open Characteristic.Upper DiagonalWeights BarCoderivation
variable (F : MF S f m n)

variable (k)
def projection : Assemble.Sheet (index k F) (Roll.L k F) where
  a i := ((data k F).atom i).comp (entry k F i)
  grade i x := ⟨entry k F i x,rfl⟩
  one := (congrArg ((data k F).atom 0) (Subtype.ext (coord_one F))).trans (data k F).atom_one
  prod {i j l} e x y := by
    subst l
    exact (congrArg ((data k F).atom (i+j)) (Subtype.ext (coord_product F rfl x y))).trans
      ((data k F).atom_mul i j (entry k F i x) (entry k F j y)).symm
  chain i x := (congrArg ((data k F).atom (i+1)) (Subtype.ext (coord_d k F x))).trans
    ((data k F).diff_atom i (entry k F i x)).symm

theorem verified : (projection k F).Test := by
  apply (projection k F).test_of_coords
  · intro i
    exact ((data k F).inj i).comp (entry_bij k F i).injective
  · rintro i _ ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := (entry_bij k F i).surjective a
    exact ⟨x,rfl⟩

abbrev world (f : S) : Category.{u,u,u+1} k :=
  Slice.factors (AddMonoidAlgebra.single 1 f) (algebraMap k S)

def dgEdge : COS.Edge (Assemble.dg ((world k f).dg.atLabel (X F))) (Roll.L k F) :=
  (projection k F).edge (verified k F)

#print axioms projection
#print axioms verified
#print axioms dgEdge

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
