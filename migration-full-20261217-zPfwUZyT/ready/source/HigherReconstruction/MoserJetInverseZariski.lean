import HigherReconstruction.MoserJetRegular

/-! Paired coordinates record an actual jet automorphism and its actual
inverse. In these coordinates inverse is a coordinate permutation;
left/right translations and truncation are regular. The noetherian
stability deduction for actual transporters can now use the paired
Zariski point topology. -/

noncomputable section
namespace HigherReconstruction.Moser.AffineZariski

open Set MvPolynomial
variable {k I J A B : Type*} [Field k]

theorem expression_rename (c : A → I → k) (e : J → I) {f : A → k}
    (h : Expression (fun a => c a ∘ e) f) : Expression c f := by
  obtain ⟨p,hp⟩ := h
  refine ⟨rename e p,fun a => ?_⟩
  rw [eval_rename]
  exact hp a

theorem induced_noetherian [Finite I] (c : A → I → k) :
    @TopologicalSpace.NoetherianSpace A (TopologicalSpace.induced c (affineTopology I k)) := by
  letI : TopologicalSpace (I → k) := affineTopology I k
  letI : TopologicalSpace A := TopologicalSpace.induced c (affineTopology I k)
  letI : TopologicalSpace.NoetherianSpace (I → k) := finite_affine_noetherian
  exact (show Topology.IsInducing c from ⟨rfl⟩).noetherianSpace

theorem induced_polynomial_continuous (c : A → I → k) (e : B → J → k) (f : A → B)
    (h : ∀ j, Expression c (fun a => e (f a) j)) :
    @Continuous _ _ (TopologicalSpace.induced c (affineTopology I k))
      (TopologicalSpace.induced e (affineTopology J k)) f := by
  letI : TopologicalSpace (I → k) := affineTopology I k
  letI : TopologicalSpace (J → k) := affineTopology J k
  letI : TopologicalSpace A := TopologicalSpace.induced c (affineTopology I k)
  letI : TopologicalSpace B := TopologicalSpace.induced e (affineTopology J k)
  let hc : Topology.IsInducing c := ⟨rfl⟩
  let he : Topology.IsInducing e := ⟨rfl⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  obtain ⟨C,hC,eC⟩ := he.isClosed_iff.mp hS
  obtain ⟨P,eP⟩ := closed_iff.mp hC
  obtain ⟨Q,eQ⟩ := polynomial_preimage c (e ∘ f) h P
  apply hc.isClosed_iff.mpr
  refine ⟨zeroSet Q,closed_iff.mpr ⟨Q,rfl⟩,?_⟩
  rw [← eQ, Set.preimage_comp, eP, eC]

end HigherReconstruction.Moser.AffineZariski

namespace HigherReconstruction.Moser.InverseLimit

open HigherReconstruction.Moser.AffineZariski
variable {k X : Type*} [Field k] {n m : ℕ}

abbrev PairIndex (X : Type*) (n : ℕ) := AutIndex X n ⊕ AutIndex X n

def pairCoordinates (n : ℕ) (g : JetAut k X n) : PairIndex X n → k :=
  Sum.elim (autCoordinates n g) (autCoordinates n g⁻¹)

def pairedZariski (n : ℕ) : TopologicalSpace (JetAut k X n) :=
  TopologicalSpace.induced (pairCoordinates (k:=k) (X:=X) n)
    (affineTopology (PairIndex X n) k)

theorem pairedInverse :
    @Continuous _ _ (pairedZariski (k:=k) (X:=X) n) (pairedZariski n)
      (fun g : JetAut k X n => g⁻¹) := by
  apply induced_polynomial_continuous
  intro i
  cases i with
  | inl i => exact Expression.coord (Sum.inr i)
  | inr i => simpa only [pairCoordinates, Sum.elim_inr, inv_inv] using
      (Expression.coord (c:=pairCoordinates (k:=k) n) (Sum.inl i))

variable [Fintype X]

theorem pairedNoetherian :
    @TopologicalSpace.NoetherianSpace (JetAut k X n) (pairedZariski n) :=
  induced_noetherian _

theorem pairedLeft (f : JetAut k X n) :
    @Continuous _ _ (pairedZariski n) (pairedZariski n) (fun g => f*g) := by
  apply induced_polynomial_continuous
  intro i
  cases i with
  | inl i => exact expression_rename _ Sum.inl (leftCoordinates f i)
  | inr i =>
    obtain ⟨p,hp⟩ := rightCoordinates f⁻¹ i
    apply expression_rename _ Sum.inr
    refine ⟨p,fun a => (hp a⁻¹).trans ?_⟩
    simp only [pairCoordinates, Sum.elim_inr, mul_inv_rev]

theorem pairedRight (f : JetAut k X n) :
    @Continuous _ _ (pairedZariski n) (pairedZariski n) (fun g => g*f) := by
  apply induced_polynomial_continuous
  intro i
  cases i with
  | inl i => exact expression_rename _ Sum.inl (rightCoordinates f i)
  | inr i =>
    obtain ⟨p,hp⟩ := leftCoordinates f⁻¹ i
    apply expression_rename _ Sum.inr
    refine ⟨p,fun a => (hp a⁻¹).trans ?_⟩
    simp only [pairCoordinates, Sum.elim_inr, mul_inv_rev]

theorem pairedDrop (h : n ≤ m) :
    @Continuous _ _ (pairedZariski m) (pairedZariski n) (JetAut.drop h : JetAut k X m → JetAut k X n) := by
  apply induced_polynomial_continuous
  intro i
  cases i with
  | inl i => exact expression_rename _ Sum.inl (dropCoordinates h i)
  | inr i =>
    obtain ⟨p,hp⟩ := dropCoordinates (k:=k) h i
    apply expression_rename _ Sum.inr
    refine ⟨p,fun a => (hp a⁻¹).trans ?_⟩
    simp only [pairCoordinates, Sum.elim_inr, map_inv]

theorem paired_actual_stable (W V : WordSeries k X)
    (points : ∀ n, Nonempty (TransportAt W V n))
    (pieces : @StabilizerOpenPiece k X _ (fun n => pairedZariski n) W) :
    HigherReconstruction.Spine.StableImages (transportDrop W V) := by
  letI : ∀ n, TopologicalSpace (JetAut k X n) := fun n => pairedZariski n
  letI : ∀ n, TopologicalSpace.NoetherianSpace (JetAut k X n) := fun _ => pairedNoetherian
  exact actual_stable_of_pieces W V points
    (fun _ => pairedLeft) (fun _ => pairedRight) (fun _ => pairedInverse) pieces

#print axioms pairedInverse
#print axioms pairedDrop
#print axioms paired_actual_stable

end HigherReconstruction.Moser.InverseLimit
