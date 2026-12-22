import HigherReconstruction.PeifferStableDuality
import HigherReconstruction.PeifferOrbitCochains

/-!
Relabelling the two ordinary algebras by their stable identifications
does not change the map on the same reduced principal parts. The
cochain comparison conjugates the prescribed algebra isomorphism, not
a second choice of isomorphism.
-/
noncomputable section

namespace HigherReconstruction.ResidueDual.Parameter
universe u
open FixedPhi.Ordinary

variable {k R U S T A B : Type u} [Field k] [Ring R] [Ring U]
  [Algebra (O k) R] [Algebra (O k) U] [Algebra k R] [Algebra k U]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) U]
  [Ring S] [Ring T] [Ring A] [Ring B]
  [Algebra k S] [Algebra k T] [Algebra k A] [Algebra k B]
  (F : Parameter k S R) (G : Parameter k T U)
  (a : S ≃ₐ[k] A) (b : T ≃ₐ[k] B) (φ : A ≃ₐ[k] B)

theorem relabel_bar_fixed :
    (F.relabel a).bar (G.relabel b) φ = F.bar G ((a.trans φ).trans b.symm) := by
  apply AlgEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := F.onto z
  have hx : (F.relabel a).q (a x) = F.q x := by
    change F.q (a.symm (a x)) = F.q x
    rw [a.symm_apply_apply]
  calc
    _ = (G.relabel b).q (φ (a x)) := by rw [← hx,bar_q]
    _ = G.q (((a.trans φ).trans b.symm) x) := rfl
    _ = _ := (F.bar_q G ((a.trans φ).trans b.symm) x).symm

variable [IsLocalRing (O k)]

theorem relabel_intrinsic_loc_fixed (z : Principal k R) :
    ((F.relabel a).intrinsic (G.relabel b) φ).loc z =
      (F.intrinsic G ((a.trans φ).trans b.symm)).loc z := by
  let ψ := (a.trans φ).trans b.symm
  let t := Step.chosen F.basis (F.bar G ψ)
  have hl := (F.relabel a).intrinsic_step (G.relabel b) φ
    (relabel_bar_fixed F G a b φ) t z
  have hr := F.intrinsic_step G ψ rfl t z
  exact hl.trans hr.symm

private theorem relabel_inverse_fixed (v : Principal k U) :
    ((F.relabel a).intrinsic (G.relabel b) φ).loc.symm v =
      (F.intrinsic G ((a.trans φ).trans b.symm)).loc.symm v := by
  apply ((F.relabel a).intrinsic (G.relabel b) φ).loc.injective
  rw [LinearEquiv.apply_symm_apply,relabel_intrinsic_loc_fixed F G a b φ,
    LinearEquiv.apply_symm_apply]

theorem relabel_phiSharp_evaluation (c : List A → Omega k R) (w : List T)
    (v : Principal k U) :
    Omega.unwrap
        (push ((F.relabel a).intrinsic (G.relabel b) φ).change c (w.map b)) v =
      Omega.unwrap
        (push (F.intrinsic G ((a.trans φ).trans b.symm)).change
          (fun s : List S => c (s.map a)) w) v := by
  rw [(F.relabel a).phiSharp (G.relabel b) φ c (w.map b) v,
    F.phiSharp G ((a.trans φ).trans b.symm) (fun s : List S => c (s.map a)) w v,
    relabel_inverse_fixed F G a b φ v]
  have hword : (w.map b).map φ.symm =
      (w.map (((a.trans φ).trans b.symm).symm)).map a := by
    rw [List.map_map,List.map_map]
    apply congrArg (fun f : T → A => w.map f)
    funext x
    change φ.symm (b x) = a (a.symm (φ.symm (b x)))
    exact (a.apply_symm_apply _).symm
  rw [hword]

#print axioms relabel_bar_fixed
#print axioms relabel_intrinsic_loc_fixed
#print axioms relabel_phiSharp_evaluation
end HigherReconstruction.ResidueDual.Parameter
