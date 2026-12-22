import HigherReconstruction.MoserJetClosedModel
import HigherReconstruction.MoserActualJetFlow

/-! Chevalley applied specifically to the literal affine stabilizer and
polynomial drop equations, rather than assuming stable transporter
images. External input: Chevalley's theorem for affine algebraically
closed field points (Stacks Project 054K), followed by the nonempty
open piece of a constructible subset in its closure (e.g. Kemper,
Morphisms and Constructible Sets, Theorem 2.6). The statement is
about all finite coordinate sets, not a premise about jet transporters. -/

noncomputable section
namespace HigherReconstruction.Moser.AffineZariski

open Set MvPolynomial
universe u
def ChevalleyOpen (k : Type u) [Field k] : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J]
    (P : Set (MvPolynomial I k)) (q : J → MvPolynomial I k),
    let f : (I → k) → (J → k) := fun a j => MvPolynomial.eval a (q j)
    let S := f '' zeroSet P
    S.Nonempty →
    ∃ U : Set (J → k), @IsOpen _ (affineTopology J k) U ∧
      (U ∩ @closure _ (affineTopology J k) S).Nonempty ∧
      U ∩ @closure _ (affineTopology J k) S ⊆ S

end HigherReconstruction.Moser.AffineZariski

namespace HigherReconstruction.Moser.InverseLimit

open Set MvPolynomial
open HigherReconstruction.Moser.AffineZariski
variable {k : Type*} {X : Type} [Field k] [Fintype X]

theorem actual_open_pieces (W : WordSeries k X) (ext : ChevalleyOpen k) :
    @StabilizerOpenPiece k X _ (fun n => pairedZariski n) W := by
  classical
  intro m n h
  let S := (cyclicStab (cyclicCut m W) : Set (JetAut k X m))
  let H := (cyclicStab (cyclicCut m W)).map (JetAut.drop h)
  obtain ⟨P,hP⟩ := stabilizer_closed_model (cyclicCut m W)
  choose q hq using pairedDrop_expressions (k:=k) (X:=X) h
  let f : (PairIndex X m → k) → (PairIndex X n → k) :=
    fun a j => MvPolynomial.eval a (q j)
  have sim (g : JetAut k X m) : f (pairCoordinates m g) = pairCoordinates n (JetAut.drop h g) :=
    funext (fun i => hq i g)
  have im : f '' zeroSet P = pairCoordinates n '' (H : Set (JetAut k X n)) := by
    change f '' zeroSet P = pairCoordinates n '' ((cyclicStab (cyclicCut m W)).map (JetAut.drop h) : Set _)
    rw [← hP, Subgroup.coe_map, Set.image_image, Set.image_image]
    exact congrArg (fun u : JetAut k X m → PairIndex X n → k => u '' S) (funext sim)
  have hn : (f '' zeroSet P).Nonempty := by
    rw [im]
    exact ⟨_,1,H.one_mem,rfl⟩
  obtain ⟨U,uo,uh,ui⟩ := ext _ _ P q hn
  letI : TopologicalSpace (PairIndex X n → k) := affineTopology (PairIndex X n) k
  letI : TopologicalSpace (JetAut k X n) := pairedZariski n
  let E : Topology.IsInducing (pairCoordinates (k:=k) (X:=X) n) := ⟨rfl⟩
  have hU : IsOpen U := uo
  have hx : (U ∩ closure (pairCoordinates n '' (H : Set (JetAut k X n)))).Nonempty := by
    change (U ∩ closure (f '' zeroSet P)).Nonempty at uh
    rwa [← im]
  have hi : U ∩ closure (pairCoordinates n '' (H : Set (JetAut k X n))) ⊆
      pairCoordinates n '' (H : Set (JetAut k X n)) := by
    change U ∩ closure (f '' zeroSet P) ⊆ f '' zeroSet P at ui
    rwa [← im]
  refine ⟨pairCoordinates n ⁻¹' U, hU.preimage E.continuous,?_,?_⟩
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨g,hg,rfl⟩ := hi ha
    exact ⟨g,ha.1,subset_closure hg⟩
  · rintro g ⟨hg,hgc⟩
    have mem : pairCoordinates n g ∈ U ∩ closure (pairCoordinates n '' (H : Set (JetAut k X n))) :=
      ⟨hg,by simpa only [E.closure_eq_preimage_closure_image, mem_preimage] using hgc⟩
    obtain ⟨z,hz,eq⟩ := hi mem
    exact (autCoordinates_injective n (funext fun i => congrFun eq (Sum.inl i))) ▸ hz

variable [DecidableEq X] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]

theorem cyclic_equiv_from_chevalley_flow (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (hflow : ∀ n, 2 ≤ n → ActualLocalFlow W V eq n)
    (conn : ∀ E : Set k, E.Finite → IsPreconnected Eᶜ)
    (ext : ChevalleyOpen k) :
    ∃ A : JetTower k X (fun _ : X => 1),
      ArrowApprox (fun _ : X => 1) (allComms k (fun _ : X => 1))
        ((A.toEquiv W).val - V.val) := by
  apply cyclic_equiv_from_actual_flow W V eq hflow conn
  exact paired_actual_stable W V
    (transport_points_from_order_two W V (fun n hn => jetTransport_from_actual_flow W V eq n (hflow n hn) conn))
    (actual_open_pieces W ext)

#print axioms actual_open_pieces
#print axioms cyclic_equiv_from_chevalley_flow

end HigherReconstruction.Moser.InverseLimit
