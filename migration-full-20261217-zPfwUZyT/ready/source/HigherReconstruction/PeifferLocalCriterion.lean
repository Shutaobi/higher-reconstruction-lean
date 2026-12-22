import HigherReconstruction.PeifferSemiLocal
import HigherReconstruction.PeifferButterflyCut

/-!
# The local-base and zero-coefficient cases of the fixed-label criterion

The finite-MaxSpec premise is derived, not passed in.  When the coefficient
module is zero, no semilocality or scalar-endomorphism argument is needed.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open HHPrimitive PeifferLinear PeifferBridge TwoTerm HHBarMap.DGSide
namespace Labelled
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [Nontrivial A] [Nontrivial B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {Λ Γ U V : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b) (φ : A ≃ₐ[k] B)

theorem local_cyclic
    {O R ι₀ : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Ring R] [Algebra O R] [Module O N] [Fintype ι₀]
    (frame : FixedPhi.DualFrame b O R ι₀) (c : FixedPhi.Change a b φ)
    (u : X.Choice) (v : Y.Choice) :
    COS.Over φ (Kernel.algebra X) (Kernel.algebra Y) ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) := by
  letI := SemiLocal.dual O frame
  exact direct_dual p q φ frame c u v

variable [Subsingleton N] (c : FixedPhi.Change a b φ)

def zeroFirst : FixedPhi.FirstIso (minimal p s) (minimal q r) where
  h0 := φ
  unary := c.coeff
  kcomm := c.kcomm
  binary := fun _ _ => 0
  normal := by constructor <;> intros <;> exact Subsingleton.elim _ _
  arity3 := Subsingleton.elim _ _

include p q c in
theorem zero_span : Nonempty (COS.Span φ (Kernel.algebra X) (Kernel.algebra Y)) :=
  ⟨Butterfly.span p q (zeroFirst p q φ c)⟩

theorem zero_cyclic (u : X.Choice) (v : Y.Choice) :
    COS.Over φ (Kernel.algebra X) (Kernel.algebra Y) ∧
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) := by
  obtain ⟨S⟩ := zero_span p q φ c
  refine ⟨S.over,?_⟩
  have sub (w z : b.HH3) : w = z := by
    induction w using Submodule.Quotient.induction_on with
    | _ x =>
      induction z using Submodule.Quotient.induction_on with
      | _ y =>
        have e : x = y := Subtype.ext (Subsingleton.elim _ _)
        rw [e]
  apply Set.ext
  intro w
  constructor
  · intro _
    exact ⟨1,sub _ _⟩
  · intro _
    exact ⟨_,FixedPhi.mem_cyclic _,sub _ _⟩

#print axioms local_cyclic
#print axioms zero_span
#print axioms zero_cyclic
end Labelled

open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
variable (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C W.words.fragment.H0 M} {b : FixedPhi.Actions k D Z.words.fragment.H0 N}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : Coefficients (balanced W) s a) (q : Coefficients (balanced Z) r b)

theorem local_cyclic
    {O R ι₀ : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Ring R] [Algebra O R] [Module O N] [Fintype ι₀]
    (frame : FixedPhi.DualFrame b O R ι₀) (c : FixedPhi.Change a b φ)
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    COS.Over (cutLabel W Z φ) (cutSide W) (cutSide Z) ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) :=
  (cut_path_iff W Z φ).trans (Labelled.local_cyclic p q φ frame c u v)

theorem zero_cyclic [Subsingleton N] (c : FixedPhi.Change a b φ)
    (u : (balanced W).Choice) (v : (balanced Z).Choice) :
    COS.Over (cutLabel W Z φ) (cutSide W) (cutSide Z) ∧
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) := by
  obtain ⟨h,t⟩ := Labelled.zero_cyclic p q φ c u v
  exact ⟨(cut_path_iff W Z φ).mpr h,t⟩

#print axioms local_cyclic
#print axioms zero_cyclic
end Adjoined
end HigherReconstruction.PeifferBar

