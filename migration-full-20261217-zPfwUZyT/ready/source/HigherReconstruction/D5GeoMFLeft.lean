import HigherReconstruction.D5GeoMFLeibniz

/-! Left multiplication by a closed even element on the two complexes. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

variable (F : MF S f m n)

def leftU (a : E S m n) : U S m n →ₗ[S] U S m n where
  toFun := eu a
  map_add' := by
    intro x y;apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp [eu]
  map_smul' := by
    intro c x;apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp [eu]

def leftE (a : E S m n) : E S m n →ₗ[S] E S m n where
  toFun := ee a
  map_add' := by
    intro x y;apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp [ee]
  map_smul' := by
    intro c x;apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp [ee]

def left (a : F.ZE K) : Morph (F.chain K) (F.chain K) where
  f := (leftU a.val).restrictScalars K
  g := (leftE a.val).restrictScalars K
  d x := by
    change F.d (eu a.val x)=ee a.val (F.d x)
    rw [d_eu,e_z];simp [uu]
  e y := by
    change F.e (ee a.val y)=eu a.val (F.e y)
    rw [e_ee,e_z];simp [ue]

theorem left_odd (a : F.ZE K) (x : F.ZU K) : (F.left a).cycles x = F.zEU a x := rfl

theorem left_even (a : F.ZE K) (y : F.ZE K) :
    (F.left a).flip.cycles y = F.zEE a y := rfl

variable (D : Disk K S T)

theorem left_cut (a : F.ZE K) (x : U S m n) :
    (F.cut D).f ((F.left a).f x) =
      ((D.reduce F).left ((F.cut D).flip.cycles a)).f ((F.cut D).f x) :=
  cut_eu D a.val x

theorem left_times (a : F.ZE K) (x : E S m n) :
    (F.times D).g ((F.left a).g x) = (F.left a).g ((F.times D).g x) := by
  change D.t • ee a.val x = ee a.val (D.t • x)
  apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp [ee]

def time : F.ZE K := (F.times D).flip.cycles (F.unity K)

theorem time_odd (x : F.ZU K) : (F.times D).cycles x = F.zEU (F.time D) x := by
  apply Subtype.ext
  change D.t • (show U S m n from x.val) = eu
    (D.t • (show E S m n from (LinearMap.id,LinearMap.id))) x.val
  apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> rfl

theorem time_even (x : F.ZE K) : (F.times D).flip.cycles x = F.zEE (F.time D) x := by
  apply Subtype.ext
  change D.t • (show E S m n from x.val) = ee
    (D.t • (show E S m n from (LinearMap.id,LinearMap.id))) x.val
  apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> rfl

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
