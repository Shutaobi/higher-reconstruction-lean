import HigherReconstruction.HHAngularCFOrderSum

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

open Cubic
variable (π : Equiv.Perm (Slot b m))

theorem allDual_pull :
    allDual (pull G π) (c ∘ π) v = allDual G c v :=
  Equiv.sum_comp π (fun t => if Sum.inl (G.src t) = v then dual c t else 0)

theorem originalPrefix_pull :
    originalPrefix (pull G π) (c ∘ π) d v = originalPrefix G c d v := by
  simp only [originalPrefix,allDual_pull]

theorem initial_pull :
    initial (pull G π) (c ∘ π) d e = initial G c d (π e) := by
  simp only [initial,originalPrefix_pull]; rfl

theorem originalDegree_pull (i : Fin (b+1)) :
    originalDegree (pull G π) (c ∘ π) d i = originalDegree G c d i :=
  congrArg (d (.inl i) + ·) (Equiv.sum_comp π (fun t => if G.src t = i then dual c t else 0))

theorem common_pull :
    common (pull G π) (c ∘ π) d = common G c d := by
  simp only [common,originalDegree_pull,initial_pull]
  rw [Equiv.sum_comp π (initial G c d)]

theorem exponent_pull :
    exponent (pull G π) (c ∘ π) d =
      common G c d + orderSum (pair G c) ((reverseSlots b m).map π) := by
  rw [exponent_order,common_pull,order_map]
  rfl

theorem fibre_pull (i : Fin (b+1)) (x : Option I) :
    (fibre (pull G π) (c ∘ π) i x).card = (fibre G c i x).card := by
  have h : (fibre (pull G π) (c ∘ π) i x).map π.toEmbedding = fibre G c i x := by
    ext y
    simp [fibre,outgoing,Cubic.pull]
  rw [← h,Finset.card_map]

theorem binding_pull (a : Profile b I) :
    binds (pull G π) (c ∘ π) a ↔ binds G c a := by
  simp only [binds,fibre_pull]

theorem volume_pull (t : List (Slot b m)) :
    ((t.filter fun e => (pull G π).dst e = v).map
      (fun e => (flag ((c ∘ π) e)).hit k)) =
    (((t.map π).filter fun e => G.dst e = v).map (fun e => (flag (c e)).hit k)) := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    by_cases h : G.dst (π e) = v <;> simp [Cubic.pull,h] at ih ⊢ <;> exact ih

#print axioms allDual_pull
#print axioms initial_pull
#print axioms originalDegree_pull
#print axioms common_pull
#print axioms exponent_pull
#print axioms fibre_pull
#print axioms binding_pull
#print axioms volume_pull
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
