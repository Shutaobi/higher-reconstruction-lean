import HigherReconstruction.HHAngularCFIndependent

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



namespace Cross


variable (P : Palette k I) (G : Graph b m)

def constant (r : Option I) : Colour b m I := fun _ => r

/-- Ordered product of the actual τ sums, with no global colour
assignment. For each choice, evaluate the target then the source
derivative before advancing to the next slot. -/
def product (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) :
    List (Slot b m) → Exterior k I
  | [] => if a = 0 then ((vertices b m).map x).prod else 0
  | e::l => ∑ r : Option I,
      (a (G.src e,r) : k) • Weight.χ k (crossing G (constant r) a d₀ e) •
        product (remaining a (G.src e,r)) (subtract G (constant r) d₀ e)
          (applyCoord P G (constant r) x e) l

def fixed (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) :
    (l : List (Slot b m)) → (Fin l.length → Option I) → Exterior k I
  | [],_ => if a = 0 then ((vertices b m).map x).prod else 0
  | e::l,f =>
      (a (G.src e,f (0 : Fin (l.length+1))) : k) • Weight.χ k (crossing G (constant (f (0 : Fin (l.length+1)))) a d₀ e) •
        fixed (remaining a (G.src e,f (0 : Fin (l.length+1)))) (subtract G (constant (f (0 : Fin (l.length+1)))) d₀ e)
          (applyCoord P G (constant (f (0 : Fin (l.length+1)))) x e) l (fun i => f i.succ)

theorem expand (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ)
    (x : Inputs (Vertex b m) k I) (l : List (Slot b m)) :
    product P G a d₀ x l = ∑ f, fixed P G a d₀ x l f := by
  induction l generalizing a d₀ x with
  | nil => simp [fixed,product]
  | cons e l ih =>
    let E := Fin.consEquiv (n:=l.length) (fun _ => Option I)
    refine Eq.trans ?_ (Equiv.sum_comp E (fixed P G a d₀ x (e::l)))
    rw [Fintype.sum_prod_type, product]
    apply sum_congr rfl
    intro r _
    rw [ih,smul_sum,smul_sum]
    apply sum_congr rfl
    intro f _
    simp only [fixed,E,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]

theorem evaluate (c : Colour b m I) (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ)
    (x : Inputs (Vertex b m) k I) (l : List (Slot b m)) :
    fixed P G a d₀ x l (c ∘ l.get) = run P G c a d₀ x l := by
  induction l generalizing a d₀ x with
  | nil => rfl
  | cons e l ih =>
    rw [fixed,run]
    rw [← ih]
    rfl

def indexSlots (b m : ℕ) : Fin (reverseSlots b m).length ≃ Slot b m :=
  Equiv.ofBijective (reverseSlots b m).get
    ⟨List.nodup_iff_injective_get.mp slots_unique, fun e => List.mem_iff_get.mp (slots_total e)⟩

theorem expansion (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ)
    (x : Inputs (Vertex b m) k I) :
    product P G a d₀ x (reverseSlots b m) =
      ∑ c : Colour b m I, run P G c a d₀ x (reverseSlots b m) := by
  rw [expand]
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr (indexSlots b m).symm (Equiv.refl (Option I)))
  intro c
  exact (evaluate P G c a d₀ x _).symm

#print axioms expand
#print axioms evaluate
#print axioms indexSlots
#print axioms expansion
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
