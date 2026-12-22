import HigherReconstruction.HHAngularCFEquation
/-! Cattaneo–Felder Appendix A.8, the actual finite index of top
graphs. We enumerate edge *sets* (no duplicate orientations and no
loops), not all numberings. Each set is put in bijection with the
coordinate slots of the chart, to be used simultaneously for the
rows of its determinant and the ordered tensor operator. -/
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

abbrev Arc (b m : ℕ) := Fin (b+1) × Vertex b m

def valid (s : Finset (Arc b m)) : Prop :=
  s.card = 2*(b+1)+m-2 ∧ ∀ a ∈ s, a.2 ≠ .inl a.1

abbrev Top (b m : ℕ) := {s : Finset (Arc b m) // valid s}

def address : Vertex b m → ℕ
  | .inl i => i.val
  | .inr j => b+1+j.val

def position : Slot b m → ℕ
  | .inl (i,false) => 2*i.val
  | .inl (i,true)  => 2*i.val+1
  | .inr j => 2*b + j.val

theorem address_injective : Function.Injective (@address b m) := by
  intro s t e
  cases s <;> cases t <;> simp only [address] at e <;> simp <;> omega

theorem position_injective : Function.Injective (@position b m) := by
  intro s t e
  rcases s with ⟨i,_|_⟩|i <;> rcases t with ⟨j,_|_⟩|j <;>
    simp only [position] at e <;> simp <;> omega

/-- Coordinates are x₂,y₂,…,xₙ,yₙ and then the ordered ground points.
The origin is fixed at z₁=i, not by freezing the two outside points. -/
def afterSlot (i j : Slot b m) : Prop := position j ≤ position i

local instance : DecidableRel (@afterSlot b m) := fun i j =>
  inferInstanceAs (Decidable (position j ≤ position i))
local instance : IsTrans (Slot b m) afterSlot :=
  ⟨fun _ _ _ a t => Nat.le_trans t a⟩
local instance : IsAntisymm (Slot b m) afterSlot :=
  ⟨fun _ _ a t => position_injective (Nat.le_antisymm t a)⟩
local instance : IsTotal (Slot b m) afterSlot :=
  ⟨fun i j => Nat.le_total (position j) (position i)⟩

/-- Operators in the ordered product act from right to left. -/
def reverseSlots (b m : ℕ) : List (Slot b m) := univ.sort afterSlot

theorem slots_sorted : List.Pairwise afterSlot (reverseSlots b m) :=
  Finset.sort_sorted _ _
theorem slots_unique : (reverseSlots b m).Nodup := Finset.sort_nodup _ _
theorem slots_total (e : Slot b m) : e ∈ reverseSlots b m := by
  simp [reverseSlots]

def vertices (b m : ℕ) : List (Vertex b m) :=
  ((List.finRange (b+1)).map Sum.inl) ++ ((List.finRange m).map Sum.inr)

theorem vertices_unique : (vertices b m).Nodup := by
  rw [vertices,List.nodup_append]
  refine ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective,?_⟩
  intro v h u h'
  rcases List.mem_map.mp h with ⟨i,_,rfl⟩
  obtain ⟨j,_,e⟩ := List.mem_map.mp h'
  subst u
  exact fun H => by cases H

theorem vertices_complete : (vertices b m).toFinset = univ := by
  ext v
  cases v <;> simp [vertices]

def number (s : Top b m) : Slot b m ≃ ↥s.val :=
  Fintype.equivOfCardEq (by rw [dimension,Fintype.card_coe,s.property.1])

def frame (s : Top b m) : Graph b m where
  src e := (number s e).val.1
  dst e := (number s e).val.2
  proper e := s.property.2 _ (number s e).property
  simple := fun _ _ h => (number s).injective (Subtype.ext h)

def edges (G : Graph b m) : Top b m :=
  ⟨univ.image (fun i => (G.src i,G.dst i)), by
    constructor
    · rw [card_image_of_injective _ G.simple,card_univ,dimension]
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact G.proper i⟩

theorem edges_frame (s : Top b m) : edges (frame s) = s := by
  apply Subtype.ext
  ext a
  change a ∈ (univ : Finset (Slot b m)).image (fun e => (number s e).val) ↔ _
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (number s i).property
  intro h
  exact mem_image.mpr ⟨(number s).symm ⟨a,h⟩,mem_univ _,
    congrArg Subtype.val ((number s).apply_symm_apply ⟨a,h⟩)⟩

theorem unique_frame : Function.Injective (@frame b m) :=
  Function.LeftInverse.injective edges_frame

theorem represented (G : Graph b m) :
    ∃! s : Top b m, ∃ π : Equiv.Perm (Slot b m),
      (∀ i,(frame s).src (π i) = G.src i) ∧ (∀ i,(frame s).dst (π i) = G.dst i) := by
  let x : Slot b m → ↥(edges G).val := fun i =>
    ⟨(G.src i,G.dst i),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective x := by
    constructor
    · exact fun _ _ h => G.simple (congrArg Subtype.val h)
    · rintro ⟨a,ha⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact ⟨i,rfl⟩
  refine ⟨edges G,?_,?_⟩
  · let e := Equiv.ofBijective x bij
    let π := e.trans (number (edges G)).symm
    have eq (i : Slot b m) : number (edges G) (π i) = x i :=
      (number (edges G)).apply_symm_apply (e i)
    exact ⟨π,fun i => congrArg (fun a => a.val.1) (eq i),
      fun i => congrArg (fun a => a.val.2) (eq i)⟩
  · rintro s ⟨π,u,v⟩
    conv_lhs => rw [← edges_frame s]
    apply Subtype.ext
    ext a
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,rfl⟩ := π.surjective i
      exact mem_image.mpr ⟨j,mem_univ _,Prod.ext (u j).symm (v j).symm⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨π j,mem_univ _,Prod.ext (u j) (v j)⟩

#print axioms address_injective
#print axioms position_injective
#print axioms slots_sorted
#print axioms vertices_unique
#print axioms vertices_complete
#print axioms edges_frame
#print axioms represented
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
