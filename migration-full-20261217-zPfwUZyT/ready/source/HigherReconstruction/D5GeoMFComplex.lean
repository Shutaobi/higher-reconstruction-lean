import HigherReconstruction.D5GeoParityRealization
import HigherReconstruction.GPReduce

/-!
Endomorphism complex of an actual matrix factorization. The first
entry in either parity has source F₀ = Sⁿ. Composition is right to
left, and the differential on an odd entry is an anticommutator.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

abbrev E (S : Type u) [CommRing S] (m n : ℕ) :=
  ((Fin n → S) →ₗ[S] (Fin n → S)) × ((Fin m → S) →ₗ[S] (Fin m → S))

abbrev U (S : Type u) [CommRing S] (m n : ℕ) :=
  ((Fin n → S) →ₗ[S] (Fin m → S)) × ((Fin m → S) →ₗ[S] (Fin n → S))

def ee (a b : E S m n) : E S m n := (a.1.comp b.1,a.2.comp b.2)
def eu (a : E S m n) (b : U S m n) : U S m n := (a.2.comp b.1,a.1.comp b.2)
def ue (b : U S m n) (a : E S m n) : U S m n := (b.1.comp a.1,b.2.comp a.2)
def uu (a b : U S m n) : E S m n := (a.2.comp b.1,a.1.comp b.2)

variable (F : MF S f m n)

def block : U S m n := (F.d₀,F.d₁)

def d : U S m n →ₗ[S] E S m n where
  toFun x := uu F.block x + uu x F.block
  map_add' x y := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
      simp [uu,map_add] <;> abel
  map_smul' a x := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
      simp [uu,smul_add]

def e : E S m n →ₗ[S] U S m n where
  toFun y := ue F.block y - eu y F.block
  map_add' x y := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
      simp [ue,eu,map_add] <;> abel
  map_smul' a x := by
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
      simp [ue,eu,smul_sub]

theorem ed (x : U S m n) : F.e (F.d x)=0 := by
  apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
    simp [e,d,block,ue,eu,uu,F.d₀₁,F.d₁₀,add_comm]

theorem de (x : E S m n) : F.d (F.e x)=0 := by
  apply Prod.ext <;> apply LinearMap.ext <;> intro z <;>
    simp [e,d,block,ue,eu,uu,F.d₀₁,F.d₁₀]

def chain (K : Type u) [Field K] [Algebra K S] : Complex K where
  U := U S m n
  V := E S m n
  d := F.d.restrictScalars K
  e := F.e.restrictScalars K
  ed := F.ed
  de := F.de

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
