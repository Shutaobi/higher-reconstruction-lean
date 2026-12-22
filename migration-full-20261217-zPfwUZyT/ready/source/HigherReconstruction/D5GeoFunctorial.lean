import HigherReconstruction.D5GeoSurface
import HigherReconstruction.D5GeoMarking

/-!
# Base change of the family, including the formal Cartan arc
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]


variable {A D : Type*} [CommRing A] [CommRing D] (f : A →+* D)

theorem map_F (b : Vec A) : (familyF b).map f = familyF (f ∘ b) := by
  simp only [familyF,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply,map_pow f]

theorem map_G (b : Vec A) : (familyG b).map f = familyG (f ∘ b) := by
  rw [familyG,familyG,← map_F]
  ext n
  rw [Polynomial.coeff_map,Polynomial.coeff_divX,Polynomial.coeff_divX,Polynomial.coeff_map]

theorem map_H (b : Vec A) (x y z : A) :
    f (familyH b x y z) = familyH (f ∘ b) (f x) (f y) (f z) := by
  rw [familyH,familyH,← map_G,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  simp only [map_add,map_mul,map_pow,map_ofNat,orbitProduct,Function.comp_apply,map_prod]

theorem map_marked (m : Marking K) (η : K →+* A) (b : Vec A) :
    f ∘ m.over η b = m.over (f.comp η) (f ∘ b) := funext (m.over_ring η f b)

open Singular

theorem map_arc (η : K →+* A) (T : A) (c : K) :
    f ∘ cartanArc η T c = cartanArc (f.comp η) (f T) c := by
  funext i
  fin_cases i <;> exact map_rootCore f η T c _ _ _ _ _

def momentE (b : Vec A) : Vec A :=
  ![b 0-b 1,b 1-b 2,b 2-b 3,b 3-b 4,b 3+b 4]

theorem map_moment (b : Vec A) : f ∘ momentE b = momentE (f ∘ b) := by
  funext i
  fin_cases i <;> first | exact map_sub f _ _ | exact map_add f _ _


end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
