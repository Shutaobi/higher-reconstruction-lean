import HigherReconstruction.MoserAffineZariski
import HigherReconstruction.MoserFinitePencil
import HigherReconstruction.MoserActualStable

/-! Actual jet automorphism coordinates and their induced Noetherian
Zariski topology, for every order. The coordinate map comes from the
images of the actual generators, not an arbitrary abstract embedding. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set TopologicalSpace
open HigherReconstruction.Moser.AffineZariski

variable {k X : Type*} [Field k]

abbrev AutIndex (X : Type*) (n : ℕ) := X × JetIndex X n

def autCoordinates (n : ℕ) (g : JetAut k X n) : AutIndex X n → k :=
  fun i => coefficientMap n (g.val.assign i.1) i.2

theorem autCoordinates_injective (n : ℕ) :
    Function.Injective (autCoordinates (k:=k) (X:=X) n) := by
  intro f g h
  apply Subtype.ext
  apply JetEndo.generator_ext
  intro x
  apply coefficient_injective n
  funext i
  exact congrFun h (x,i)

def jetZariski (n : ℕ) : TopologicalSpace (JetAut k X n) :=
  TopologicalSpace.induced (autCoordinates (k:=k) (X:=X) n)
    (affineTopology (AutIndex X n) k)

theorem jetZariski_noetherian [Fintype X] (n : ℕ) :
    @NoetherianSpace (JetAut k X n) (jetZariski n) := by
  letI : TopologicalSpace (AutIndex X n → k) := affineTopology (AutIndex X n) k
  letI : TopologicalSpace (JetAut k X n) := jetZariski n
  letI : NoetherianSpace (AutIndex X n → k) := finite_affine_noetherian
  exact (show Topology.IsInducing (autCoordinates (k:=k) (X:=X) n) from ⟨rfl⟩).noetherianSpace

theorem jetZariski_closed_iff (n : ℕ) (S : Set (JetAut k X n)) :
    @IsClosed (JetAut k X n) (jetZariski n) S ↔
      ∃ P : Set (MvPolynomial (AutIndex X n) k), S = autCoordinates n ⁻¹' zeroSet P := by
  letI : TopologicalSpace (AutIndex X n → k) := affineTopology (AutIndex X n) k
  letI : TopologicalSpace (JetAut k X n) := jetZariski n
  let e : Topology.IsInducing (autCoordinates (k:=k) (X:=X) n) := ⟨rfl⟩
  rw [e.isClosed_iff]
  constructor
  · rintro ⟨C,hC,he⟩
    have hc' : C ∈ closedFamily (AutIndex X n) k := closed_iff.mp hC
    obtain ⟨P,rfl⟩ := hc'
    exact ⟨P,he.symm⟩
  · rintro ⟨P,rfl⟩
    exact ⟨zeroSet P, closed_iff.mpr ⟨P,rfl⟩,rfl⟩

#print axioms autCoordinates_injective
#print axioms jetZariski_noetherian
#print axioms jetZariski_closed_iff

end HigherReconstruction.Moser.InverseLimit
