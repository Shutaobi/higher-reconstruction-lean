import HigherReconstruction.DiagonalBRTVNativeKbStandardTriangle31
import HigherReconstruction.DiagonalBRTVNativeKbSameRepThreeSquares31

/-! The two actual standard triangles of homotopic representatives
on the same native labels are isomorphic. The first two maps are
identities and the third is the original block homotopy comparison,
with the old signed [1] on the last square. This is an ordinary
triangle isomorphism, not a distinguishedness or repletion claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

local notation "Qk" => chainToKb R

variable (f g : A ⟶ B)
variable (H : ∀ i : ℤ, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
variable (hH : ∀ i x, f.app (i+1) x - g.app (i+1) x =
  B.cochain.d i (H i x) + H (i+1) (A.cochain.d (i+1) x))

def actualNativeKbSameRepTriangleIso31 :
    letI := actualNativeKbHasShift31 R
    actualNativeKbStandardTriangle31 f ≅ actualNativeKbStandardTriangle31 g :=
  @CategoryTheory.Pretriangulated.Triangle.isoMk (Kbounded R) _ (actualNativeKbHasShift31 R)
    (actualNativeKbStandardTriangle31 f) (actualNativeKbStandardTriangle31 g)
    (Iso.refl ((Qk).obj A)) (Iso.refl ((Qk).obj B))
    (actualNativeKbSameRepConeIso31 f g H hH)
    (actualNativeKbSameRep_firstSquare31 f g ⟨H,hH⟩)
    (actualNativeKbSameRep_secondSquare31 f g H hH)
    (actualNativeKbSameRep_thirdSquare31 f g H hH)

theorem actualNativeKbSameRepTriangleIso_first31 :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbSameRepTriangleIso31 f g H hH).hom.hom₁ = 𝟙 ((Qk).obj A) := rfl

theorem actualNativeKbSameRepTriangleIso_second31 :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbSameRepTriangleIso31 f g H hH).hom.hom₂ = 𝟙 ((Qk).obj B) := rfl

theorem actualNativeKbSameRepTriangleIso_third31 :
    letI := actualNativeKbHasShift31 R
    (actualNativeKbSameRepTriangleIso31 f g H hH).hom.hom₃ =
      (Qk).map (actualNativeChainConeHomotopyMarkedIso31 f g H hH).hom := rfl

theorem actualNativeKbSameRepTriangleIso_of_map_eq31
    (h : (Qk).map f = (Qk).map g) :
    letI := actualNativeKbHasShift31 R
    Nonempty (actualNativeKbStandardTriangle31 f ≅ actualNativeKbStandardTriangle31 g) := by
  obtain ⟨G,hG⟩ := (chainToKb_map_eq_iff f g).mp h
  exact ⟨actualNativeKbSameRepTriangleIso31 f g G hG⟩

#print axioms actualNativeKbSameRepTriangleIso31
#print axioms actualNativeKbSameRepTriangleIso_first31
#print axioms actualNativeKbSameRepTriangleIso_second31
#print axioms actualNativeKbSameRepTriangleIso_third31
#print axioms actualNativeKbSameRepTriangleIso_of_map_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
