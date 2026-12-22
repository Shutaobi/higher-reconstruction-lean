import HigherReconstruction.PeifferCountKeller
import HigherReconstruction.PeifferJetTransfer
/-! # Terminal post-point reduction of §3.2, not the §3.1 theorem
The result supplies the exact residual data over K and a one-way transfer
of contact back to k.  It deliberately does not assert formality,
contact over K, or that an arbitrary perfect-generator zigzag descends. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3600

open PointRecovery.Morita Moser.AffineZariski HExt.Polar
variable {B : Type w} [Fintype B] {e : Bool} {b : I → P k I} {c : B → P k B}
variable {f : P k I} {g : P k B}

structure Reduced (f : P k I) (g : P k B) (e : Bool)
    (b : I → P k I) (c : B → P k B) : Prop where
  card : Fintype.card I = Fintype.card B
  left : Splits f b
  left_deep : HExt.Deep b
  right : Splits g c
  right_deep : HExt.Deep c
  common : Common (Coord I e) e b c

theorem reduce (ext : Universal k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (exists_model : Existence k I) (inverse_compose : Along k I B)
    (card : Fintype.card I = Fintype.card B)
    (sp : Splits f b) (db : HExt.Deep b) (sq : Splits g c) (dc : HExt.Deep c)
    (z : Zigzag (HExt.model b e) (HExt.model c e)) :
    ∃ L : Subfield k, Countable L ∧ ∃ (ι : L →+* K) (D : Packet L I B e (Coord I e)),
      D.Valid ∧ MvPowerSeries.map L.subtype D.left.f = f ∧ columns L.subtype D.left.b = b ∧
      MvPowerSeries.map L.subtype D.right.f = g ∧ columns L.subtype D.right.b = c ∧
      Reduced (MvPowerSeries.map ι D.left.f) (MvPowerSeries.map ι D.right.f) e
        (columns ι D.left.b) (columns ι D.right.b) ∧
      (Contact (MvPowerSeries.map ι D.left.f) (MvPowerSeries.map ι D.right.f) → Contact f g) := by
  obtain ⟨L,hL,D,v,hf,hb,hg,hc⟩ :=
    field_model exists_model inverse_compose sp db sq dc z
  obtain ⟨ι⟩ := ext L hL
  have h := (D.valid_iff ι).mpr v
  refine ⟨L,hL,ι,D,v,hf,hb,hg,hc,
    ⟨card,h.source.split,h.source.deep,h.target.split,h.target.deep,h.common⟩,?_⟩
  intro p
  letI : Algebra L k := L.subtype.toAlgebra
  letI : Algebra L K := ι.toAlgebra
  have t := ContactDescent.transfer L k K ch nul card D.left.f D.right.f p
  change Contact (MvPowerSeries.map L.subtype D.left.f)
    (MvPowerSeries.map L.subtype D.right.f) at t
  rw [hf,hg] at t
  exact t

/-- Useful unbundling when only the new complex comparison is needed. -/
theorem reduce_point (ext : Universal k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (exists_model : Existence k I) (inverse_compose : Along k I B)
    (card : Fintype.card I = Fintype.card B)
    (sp : Splits f b) (db : HExt.Deep b) (sq : Splits g c) (dc : HExt.Deep c)
    (z : Zigzag (HExt.model b e) (HExt.model c e)) :
    ∃ (f' : P K I) (g' : P K B) (b' : I → P K I) (c' : B → P K B),
      Reduced f' g' e b' c' ∧ (Contact f' g' → Contact f g) := by
  obtain ⟨L,_,ι,D,_,_,_,_,_,h,t⟩ :=
    reduce ext ch nul exists_model inverse_compose card sp db sq dc z
  exact ⟨_,_,_,_,h,t⟩

#print axioms reduce
#print axioms reduce_point

end HigherReconstruction.ContactDescent.Small

