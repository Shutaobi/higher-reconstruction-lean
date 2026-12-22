import HigherReconstruction.DiagonalBRTVRemap
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace ConeTransport
variable {D E G H : Cochain.{u,v} k}

theorem cancel_pre {a : Chain D E} {b : Chain E G}
    (ha : Quasi a) (h : Quasi (b.comp a)) : Quasi b := by
  apply Table.quasi_of_bij
  intro n
  have hc : ∀ x, onH (b.comp a) n x = onH b n (onH a n x) := by
    intro x
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    rfl
  have p := onH_bij _ ha n
  have q := onH_bij _ h n
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := p.surjective x
    obtain ⟨y,rfl⟩ := p.surjective y
    exact congrArg (onH a n) (q.injective (by rw [hc,hc,e]))
  · intro y
    obtain ⟨x,hx⟩ := q.surjective y
    exact ⟨_,(hc x).symm.trans hx⟩

theorem comparison {f : Chain D E} {g : Chain G H} {p : Chain D G} {q : Chain E H}
    (hp : Quasi p) (hq : Quasi q)
    (sq : ∀ n x, g.app n (p.app n x) = q.app n (f.app n x)) : Quasi f ↔ Quasi g := by
  exact ⟨fun h => cancel_pre hp ((hq.comp h).congr (fun n x => (sq n x).symm)),
    fun h => hq.cancel ((h.comp hp).congr sq)⟩

theorem equal_on_cycles {f g : Chain D E}
    (h : ∀ n (x : D.X (n+1)), D.d (n+1) x = 0 →
      ∃ t, E.d n t = f.app (n+1) x - g.app (n+1) x) : Quasi f ↔ Quasi g := by
  have e : ∀ n, onH f n = onH g n := by
    intro n
    obtain ⟨n,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    rw [onH_cls,onH_cls,cls_eq,boundary_at]
    exact h n x.val x.property
  exact ⟨fun a => Table.quasi_of_bij _ (fun n => by rw [← e n];exact onH_bij _ a n),
    fun a => Table.quasi_of_bij _ (fun n => by rw [e n];exact onH_bij _ a n)⟩

#print axioms cancel_pre
#print axioms comparison
#print axioms equal_on_cycles
end ConeTransport

end HigherReconstruction.PointRecovery.Morita
end
