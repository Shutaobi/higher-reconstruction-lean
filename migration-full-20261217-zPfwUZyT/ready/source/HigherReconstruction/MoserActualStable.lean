import HigherReconstruction.MoserCyclicTransporter
import HigherReconstruction.JetImages

/-! Actual transporter stability from the open-piece conclusion of
Chevalley on the images of the actual stabilizer homomorphisms. The
Zariski topology and the open-piece assertion are explicit geometric
inputs; the transporter identification, closed cosets, and inverse
limit are not assumed. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set TopologicalSpace
open HigherReconstruction.JetImages

variable {k X : Type*} [Field k]

theorem actual_transport_range (W V : WordSeries k X) {m n : ℕ} (h : n ≤ m) :
    range (transportDrop W V m n h) =
      Subtype.val ⁻¹' (JetAut.drop h '' cyclicTransporter (cyclicCut m W) (cyclicCut m V)) := by
  ext T
  constructor
  · rintro ⟨S,rfl⟩
    exact ⟨S.val,S.property,rfl⟩
  · rintro ⟨g,hg,e⟩
    exact ⟨⟨g,hg⟩,Subtype.ext e⟩

variable [∀ n, TopologicalSpace (JetAut k X n)]

def StabilizerOpenPiece (W : WordSeries k X) : Prop :=
  ∀ m n (h : n ≤ m),
    let H := (cyclicStab (cyclicCut m W)).map (JetAut.drop h)
    ∃ U : Set (JetAut k X n),
      IsOpen U ∧ (U ∩ closure (H : Set (JetAut k X n))).Nonempty ∧
        U ∩ closure (H : Set (JetAut k X n)) ⊆ H

theorem closed_transport_range (W V : WordSeries k X)
    (points : ∀ n, Nonempty (TransportAt W V n))
    (left : ∀ n (g : JetAut k X n), Continuous fun x : JetAut k X n => g*x)
    (right : ∀ n (g : JetAut k X n), Continuous fun x : JetAut k X n => x*g)
    (inv : ∀ n, Continuous fun x : JetAut k X n => x⁻¹)
    (pieces : StabilizerOpenPiece W) {m n : ℕ} (h : n ≤ m) :
    IsClosed (range (transportDrop W V m n h)) := by
  obtain ⟨P⟩ := points m
  obtain ⟨U, uo, uh, ui⟩ := pieces m n h
  let H := (cyclicStab (cyclicCut m W)).map (JetAut.drop h)
  have hc : IsClosed (H : Set (JetAut k X n)) :=
    closed_of_open_piece H (left n) (right n) (inv n) uo uh ui
  rw [actual_transport_range W V h, transporter_image_coset h P.property]
  exact (coset_closed H (left n) hc (JetAut.drop h P.val)).preimage continuous_subtype_val

variable [∀ n, NoetherianSpace (JetAut k X n)]

theorem actual_stable_of_pieces (W V : WordSeries k X)
    (points : ∀ n, Nonempty (TransportAt W V n))
    (left : ∀ n (g : JetAut k X n), Continuous fun x : JetAut k X n => g*x)
    (right : ∀ n (g : JetAut k X n), Continuous fun x : JetAut k X n => x*g)
    (inv : ∀ n, Continuous fun x : JetAut k X n => x⁻¹)
    (pieces : StabilizerOpenPiece W) :
    HigherReconstruction.Spine.StableImages (transportDrop W V) :=
  stable_images_of_closed (transportDrop W V) (transportDrop_trans W V)
    (fun _ _ h => closed_transport_range W V points left right inv pieces h)

#print axioms actual_transport_range
#print axioms closed_transport_range
#print axioms actual_stable_of_pieces

end HigherReconstruction.Moser.InverseLimit
