import HigherReconstruction.KYIso
import HigherReconstruction.GKJet

/-! Recognition over the explicit algebraic-geometric inputs only. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open scoped Classical
variable {k J K L : Type} [Field k] [CharZero k] [Fintype J] [Fintype K] [Fintype L]

namespace Extension
open Weights Ordinary

variable {A : Type} [Ring A] [Algebra k A]
  {W : Series k J} {V : Series k K}

theorem iso_algebraic
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (Chain.kernel q))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V)
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra H.dg).carrier.T ≃ₐ[k] A) :
    Nonempty (Iso G H) :=
  KY.kellerYang k G H (recognize G H φ ψ q hw h (formal_criterion ch nul))

theorem compare_algebraic
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (Chain.kernel q))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    {S T : DG k} (p : Model S) (r : Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] A) :
    Nonempty (DG.Zigzag S T) :=
  compare_formal (KY.kellerYang k) q hw h ch nul p r φ ψ

theorem identifies_algebraic
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (Chain.kernel q))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    {S T : DG k} (p : Model S) (r : Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] A) :
    ∃ (z : DG.Zigzag S T) (g : A ≃ₐ[k] A),
       ∀ x, g (φ x) = ψ (Coh.along z x) :=
  identifies (KY.kellerYang k) q hw h (formal_criterion ch nul) p r φ ψ

end Extension

#print axioms Extension.iso_algebraic
#print axioms Extension.compare_algebraic
#print axioms Extension.identifies_algebraic
end HigherReconstruction.PCDual.GZ.Jacobi
