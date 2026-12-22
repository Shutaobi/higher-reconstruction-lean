import HigherReconstruction.GRCoker
import HigherReconstruction.FBTotal
import HigherReconstruction.PeifferThrough
import HigherReconstruction.D5GeoMFLeibniz

/-!
# Even cocycles on the factorization and the induced honest R-linear endomorphisms
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000



/-- The represented module is specified over the hypersurface ring R,
not postulated as an arbitrary H⁰. -/
structure Frame {h : Hyp S R} (F : MF S h.w m n)
    (M : Type u) [AddCommGroup M] [Module S M] [Module R M] where
  e : Slice S (Fin m → S) (Fin n → S) M
  first : F.d₁ = e.i

namespace Frame
variable (U : Frame F M)

def pair (F : MF S h.w m n) : Pair h m n := ⟨F.d₁,F.d₀,F.d₁₀,F.d₀₁⟩

def dual : Reduced U.e (pair F) := Classical.choice (reduced_of U.first)

variable [Algebra K S]

theorem commute (z : F.ZE K) (x : Fin m → S) :
    F.d₁ (z.val.2 x) = z.val.1 (F.d₁ x) := by
  have hx := LinearMap.congr_fun (congrArg Prod.snd (F.e_z z)) x
  exact sub_eq_zero.mp hx

theorem induce (z : F.ZE K) :
    ∃ a : Module.End R M, ∀ y, a (U.e.p y) = U.e.p (z.val.1 y) := by
  obtain ⟨b,hb⟩ := U.e.descend (U.e.p.comp z.val.1) (fun x => by
    rw [LinearMap.comp_apply,←U.first,←commute,U.first,U.e.zero])
  obtain ⟨a,ha⟩ := h.change b
  exact ⟨a,fun y => (ha _).trans (hb y)⟩

def act (z : F.ZE K) : Module.End R M := (U.induce z).choose

theorem act_on (z : F.ZE K) (v : Fin n → S) :
    U.act z (U.e.p v) = U.e.p (z.val.1 v) := (U.induce z).choose_spec v

#print axioms dual
#print axioms act_on
end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

