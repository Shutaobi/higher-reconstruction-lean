import HigherReconstruction.MHSingle
import HigherReconstruction.PeifferDeterminationIsolated

/-!
# §7.4: from the four raw Brown–Wemyss presentations to the base
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open ResidueDual Series FiniteQuotient FiniteQuotient.Standard
universe v
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type} [Field k] {R S : ℕ → Type}
  [∀ n, CommRing (R n)] [∀ n, CommRing (S n)]
  [∀ n, Algebra k (R n)] [∀ n, Algebra k (S n)]
  [IsNoetherianRing (R 0)] [IsLocalRing (R 0)]
  [IsNoetherianRing (S 0)] [IsLocalRing (S 0)]
  {G H : Type} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module (R 0) G] [Module (S 0) H]
  [IsScalarTower k (R 0) G] [IsScalarTower k (S 0) H]
  [Module.Finite (R 0) G] [Module.Finite (S 0) H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner (R 0) G)] [IsEmpty (Corner (S 0) H)]

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
variable (φ : (C (R 0) G).A k ≃ₐ[k] (C (S 0) H).A k)
  (resT : Function.Surjective (algebraMap k ((R 0) ⧸ IsLocalRing.maximalIdeal (R 0))))
  (resU : Function.Surjective (algebraMap k ((S 0) ⧸ IsLocalRing.maximalIdeal (S 0))))

variable (a : Inputs ((C (R 0) G).data k) (R 0)) (b : Inputs ((C (S 0) H).data k) (S 0))

variable {K : Cat.Perfect.{0,v} k} (x : Enhanced K a) (y : Enhanced K b)
  {κ : x.sg.O} {κ' : y.sg.O}
  {ρ : Cat.Rep k (R 0) x.sg.O} {ρ' : Cat.Rep k (S 0) y.sg.O}
  (g : ρ.Geometry x.sg.G κ) (g' : ρ'.Geometry y.sg.G κ')
  {α β : Spine.Split} (two : Cat.DG.SectionTwo R S α β x.sg.B y.sg.B κ κ')
  (d : α.dim = 3) (d' : β.dim = 3)


variable [CharZero k]

include φ resT resU g g' two d d' in
theorem reconstruction_listed
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (listed : Single.Listed k ((C (R 0) G).A k))
    (p : Extension.Model (Source.dg ((C (R 0) G).data k)))
    (q : Extension.Model (Source.dg ((C (S 0) H).data k))) :
    (∃ z : DG.Zigzag (Source.dg ((C (R 0) G).data k)) (Source.dg ((C (S 0) H).data k)),
      fullOver ((C (R 0) G).data k) ((C (S 0) H).data k)
        (induced ((C (R 0) G).data k) ((C (S 0) H).data k) z)) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧ Nonempty (R 0 ≃ₐ[k] S 0) := by
  obtain ⟨z,hz⟩ := listed_over ((C (R 0) G).data k) ((C (S 0) H).data k) ch nul listed p q φ
  have c := x.full_path y hz
  exact ⟨⟨z,hz⟩,c,(Cat.base_cut (X:=x.sg) (Y:=y.sg) resT resU g g' two (d.trans d'.symm) c).2⟩

#print axioms reconstruction_listed
end HigherReconstruction.PeifferBar.Adjoined
