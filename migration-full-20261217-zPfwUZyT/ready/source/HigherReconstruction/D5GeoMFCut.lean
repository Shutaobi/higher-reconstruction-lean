import HigherReconstruction.D5GeoMFComplex

/-! Matrix reduction and multiplication by t are chain maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

variable (F : MF S f m n) (D : Disk K S T)

def cutE (D : Disk K S T) : E S m n →ₗ[K] E T m n :=
  (D.onHom n n).prodMap (D.onHom m m)

def cutU (D : Disk K S T) : U S m n →ₗ[K] U T m n :=
  (D.onHom n m).prodMap (D.onHom m n)

theorem cut_ee (a b : E S m n) : cutE D (ee a b)=ee (cutE D a) (cutE D b) :=
  Prod.ext (D.onHom_comp _ _ _ _ _) (D.onHom_comp _ _ _ _ _)

theorem cut_eu (a : E S m n) (b : U S m n) : cutU D (eu a b)=eu (cutE D a) (cutU D b) :=
  Prod.ext (D.onHom_comp _ _ _ _ _) (D.onHom_comp _ _ _ _ _)

theorem cut_ue (a : U S m n) (b : E S m n) : cutU D (ue a b)=ue (cutU D a) (cutE D b) :=
  Prod.ext (D.onHom_comp _ _ _ _ _) (D.onHom_comp _ _ _ _ _)

theorem cut_uu (a b : U S m n) : cutE D (uu a b)=uu (cutU D a) (cutU D b) :=
  Prod.ext (D.onHom_comp _ _ _ _ _) (D.onHom_comp _ _ _ _ _)

theorem cut_block : cutU D F.block=(D.reduce F).block := rfl

def cut : Morph (F.chain K) ((D.reduce F).chain K) where
  f := cutU D
  g := cutE D
  d x := by
    change (D.reduce F).d (cutU D x)=cutE D (uu F.block x+uu x F.block)
    rw [map_add,cut_uu,cut_uu,cut_block];rfl
  e y := by
    change (D.reduce F).e (cutE D y)=cutU D (ue F.block y-eu y F.block)
    rw [map_sub,cut_ue,cut_eu,cut_block];rfl

def times : Morph (F.chain K) (F.chain K) where
  f := D.t • (LinearMap.id : U S m n →ₗ[K] U S m n)
  g := D.t • (LinearMap.id : E S m n →ₗ[K] E S m n)
  d x := map_smul F.d D.t (show U S m n from x)
  e y := map_smul F.e D.t (show E S m n from y)

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
