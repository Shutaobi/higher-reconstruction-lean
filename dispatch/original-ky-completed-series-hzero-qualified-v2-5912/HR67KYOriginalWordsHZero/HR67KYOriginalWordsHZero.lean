import HigherReconstruction.KYIso
import HigherReconstruction.KYOriginal
import HigherReconstruction.GJEquiv
import HigherReconstruction.GJFunctor
import HigherReconstruction.GXUnits

/-! # H⁰ reads the same original-arrow substitution as the native KY isomorphism

The tested class is that of a completed series in the original
degree-zero arrows, not a chosen cycle unrelated to the quotient map.
No geometric model choice or prescribed map on other dg algebras is
used here. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.KY

open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open Ordinary Weights
open scoped Classical

universe u
variable {k J K : Type u} [Field k] [Fintype J] [Fintype K]
    {W : Series k J} {V : Series k K}

private theorem sameArrow_classOf {S T : DG k} (a : DG.Arrow S T) (z : Coh.Z S) :
    Coh.arrow a (Coh.classOf S z) =
      Coh.classOf T ((wholeMap a.toMap.chain).cycles 0 z) := by
  change (wholeMap a.toMap.chain).onH 0 (Submodule.Quotient.mk z) =
    Submodule.Quotient.mk ((wholeMap a.toMap.chain).cycles 0 z)
  exact (wholeMap a.toMap.chain).onH_mk 0 z

private theorem sameIso_cycleRaw {G : Gamma (bouquet J) W} {H : Gamma (bouquet K) V}
    (e : Extension.Iso G H) (z : Coh.Z G.dg) :
    raw H ((wholeMap e.arrow.toMap.chain).cycles 0 z).val = e.E (raw G z.val) :=
  rfl

/-- The actual ordinary arrow of `KY.iso G H F hc` induces the
literal quotient map of the very same `F` on every completed original
word series. In particular no separate density/continuity step from
polynomial generators is needed. -/
theorem iso_h0_piFree
    (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V)
    (F : Free k J ≃ₐ[k] Free k K)
    (hc : CyEq (F (HigherReconstruction.PCDual.GZ.Jacobi.Chain.potential G.normal))
      (HigherReconstruction.PCDual.GZ.Jacobi.Chain.potential H.normal)) (x : Free k J) :
    h0 H (Coh.arrow (iso G H F hc).arrow ((h0 G).symm (πFree W x))) =
      πFree V (F x) := by
  let e : Extension.Iso G H := iso G H F hc
  let z : Coh.Z G.dg := cycleFor G (unpack k J (incl k J x))
    ((degree_mem G (incl k J x) 0).mp (incl_degree G x))
  let z' : Coh.Z H.dg := (wholeMap e.arrow.toMap.chain).cycles 0 z
  have hz : decode G z = asFormal x := by
    apply Subtype.ext
    change series k J (unpack k J (incl k J x)) = (asFormal x).val
    exact series_incl x
  have hs : h0 G (Coh.classOf G.dg z) = πFree W x := by
    calc
      _ = (relations W).mkQ (decode G z) := h0_value G z
      _ = (relations W).mkQ (asFormal x) := congrArg (relations W).mkQ hz
      _ = _ := rfl
  have hf : e.E (raw G z.val) = unpack k K (incl k K (F x)) := by
    change transport F (unpack k J (incl k J x)) = _
    calc
      _ = unpack k K (lift F (incl k J x)) := transport_unpack F (incl k J x)
      _ = unpack k K (base F x) := congrArg (unpack k K) (lift_incl F x)
      _ = _ := rfl
  have ht : decode H z' = asFormal (F x) := by
    apply Subtype.ext
    calc
      (decode H z').val = series k K (raw H z'.val) := decode_at H z'
      _ = series k K (e.E (raw G z.val)) := congrArg (series k K) (sameIso_cycleRaw e z)
      _ = series k K (unpack k K (incl k K (F x))) := congrArg (series k K) hf
      _ = (asFormal (F x)).val := series_incl (F x)
  have hq : h0 H (Coh.classOf H.dg z') = πFree V (F x) := by
    calc
      _ = (relations V).mkQ (decode H z') := h0_value H z'
      _ = (relations V).mkQ (asFormal (F x)) := congrArg (relations V).mkQ ht
      _ = _ := rfl
  have hrep : (h0 G).symm (πFree W x) = Coh.classOf G.dg z :=
    (congrArg ((h0 G).symm) hs.symm).trans
      (AlgEquiv.symm_apply_apply (h0 G) (Coh.classOf G.dg z))
  change h0 H (Coh.arrow e.arrow ((h0 G).symm (πFree W x))) = _
  calc
    _ = h0 H (Coh.arrow e.arrow (Coh.classOf G.dg z)) :=
      congrArg (fun y : (Coh.algebra G.dg).carrier.T => h0 H (Coh.arrow e.arrow y)) hrep
    _ = h0 H (Coh.classOf H.dg z') := congrArg (h0 H) (sameArrow_classOf e.arrow z)
    _ = _ := hq

#print axioms iso_h0_piFree
end HigherReconstruction.PCDual.GZ.Jacobi.KY
end
