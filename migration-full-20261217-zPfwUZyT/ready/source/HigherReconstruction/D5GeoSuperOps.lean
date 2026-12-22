import HigherReconstruction.D5GeoSuperGrade

/-! Differential and multiplication on homogeneous representatives. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

namespace Roll
open Unroll
variable (K)
variable (F : MF S f m n) {i j k : ℤ}

theorem diff_even (h : i%2=0) (x : E S m n) :
    (L K F).d (even K F h x) = odd K F (i:=i+1) (by omega) (F.e x) :=
  ((data K F).diff_atom i ⟨β K x,β_mem K h x⟩).trans
    (congrArg ((data K F).atom (i+1)) (Subtype.ext (δβ K F h x)))

theorem mul_ee (h : i%2=0) (g : j%2=0) (e : i+j=k) (x : E S m n) (y : E S m n) :
    even K F h x * even K F g y = even K F (i:=k) (by omega) (ee x y) := by
  subst k
  exact ((data K F).atom_mul i j ⟨β K x,β_mem K h x⟩ ⟨β K y,β_mem K g y⟩).trans
    (congrArg ((data K F).atom (i+j)) (Subtype.ext (ββ K x y)))

theorem mul_eu (h : i%2=0) (g : j%2=1) (e : i+j=k) (x : E S m n) (y : U S m n) :
    even K F h x * odd K F g y = odd K F (i:=k) (by omega) (eu x y) := by
  subst k
  exact ((data K F).atom_mul i j ⟨β K x,β_mem K h x⟩ ⟨γ K y,γ_mem K g y⟩).trans
    (congrArg ((data K F).atom (i+j)) (Subtype.ext (βγ K x y)))

theorem diff_odd (h : i%2=1) (x : U S m n) :
    (L K F).d (odd K F h x) = even K F (i:=i+1) (by omega) (F.d x) :=
  ((data K F).diff_atom i ⟨γ K x,γ_mem K h x⟩).trans
    (congrArg ((data K F).atom (i+1)) (Subtype.ext (δγ K F h x)))

theorem mul_ue (h : i%2=1) (g : j%2=0) (e : i+j=k) (x : U S m n) (y : E S m n) :
    odd K F h x * even K F g y = odd K F (i:=k) (by omega) (ue x y) := by
  subst k
  exact ((data K F).atom_mul i j ⟨γ K x,γ_mem K h x⟩ ⟨β K y,β_mem K g y⟩).trans
    (congrArg ((data K F).atom (i+j)) (Subtype.ext (γβ K x y)))

theorem mul_uu (h : i%2=1) (g : j%2=1) (e : i+j=k) (x : U S m n) (y : U S m n) :
    odd K F h x * odd K F g y = even K F (i:=k) (by omega) (uu x y) := by
  subst k
  exact ((data K F).atom_mul i j ⟨γ K x,γ_mem K h x⟩ ⟨γ K y,γ_mem K g y⟩).trans
    (congrArg ((data K F).atom (i+j)) (Subtype.ext (γγ K x y)))

end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
