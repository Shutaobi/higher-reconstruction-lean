import HigherReconstruction.PeifferKnorrerStableContact

/-! # The smaller side is detected by the actual coordinate labels -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Axis.Residual Axis.Residual.Small
universe u w
variable {k I : Type u} {J : Type w} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
  (A : Split k I J)
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200

/-- All residual variables count, including omitted variables. -/
theorem ambient_card : Fintype.card I =
    2 * Fintype.card J + (if A.o.isSome then 1 else 0) + Fintype.card A.residual := by
  classical
  let l := Finset.univ.image A.y
  let r := Finset.univ.image A.w
  let p : Finset I := match A.o with | none => ∅ | some i => {i}
  have ip : ∀ i : I, i ∈ p ↔ some i = A.o := by
    intro i; cases h : A.o <;> simp [p,h]
  have cp : p.card = (if A.o.isSome then 1 else 0) := by
    cases h : A.o <;> simp [p,h]
  have e : axes A.y A.w A.o = (l ∪ r) ∪ p := by
    ext i
    simp only [mem_axes,Finset.mem_union,ip,l,r,Finset.mem_image,Finset.mem_univ,true_and]
    tauto
  have lr : Disjoint l r := by
    rw [Finset.disjoint_left]
    intro i hl hr
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hr
    exact A.coord.apart a b hb.symm
  have lp : Disjoint (l ∪ r) p := by
    rw [Finset.disjoint_left]
    intro i hi hp
    rcases Finset.mem_union.mp hi with hl | hr
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
      exact A.coord.noLeft a ((ip _).mp hp)
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      exact A.coord.noRight a ((ip _).mp hp)
  have cl : l.card = Fintype.card J := by
    rw [Finset.card_image_of_injective _ A.coord.left,Finset.card_univ]
  have cr : r.card = Fintype.card J := by
    rw [Finset.card_image_of_injective _ A.coord.right,Finset.card_univ]
  have pos : Fintype.card {i // i ∈ axes A.y A.w A.o} = (axes A.y A.w A.o).card :=
    Fintype.card_ofFinset _ (fun _ => Iff.rfl)
  have q := Fintype.card_subtype_compl (fun i => i ∈ axes A.y A.w A.o)
  change Fintype.card A.residual = Fintype.card I - Fintype.card {i // i ∈ axes A.y A.w A.o} at q
  have bound := Finset.card_le_univ (axes A.y A.w A.o)
  rw [pos] at q
  have cd : (axes A.y A.w A.o).card =
      (Fintype.card J + Fintype.card J) + (if A.o.isSome then 1 else 0) := by
    rw [e,Finset.card_union_of_disjoint lp,Finset.card_union_of_disjoint lr,cl,cr,cp]
  have rr := q.trans (congrArg (fun n : ℕ => Fintype.card I - n) cd)
  have ll := cd ▸ bound
  omega

#print axioms ambient_card
end HigherReconstruction.Characteristic.K.HExt.Polar.Split

noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV.Hyperbolic
universe u
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5300

theorem pad_small (r : E.ReadPoint F M) :
    (0 < E.padLeft F M ↔ Fintype.card I < Fintype.card J) ∧
    (0 < E.padRight F M ↔ Fintype.card J < Fintype.card I) := by
  have a := (E.split M).ambient_card
  have b := (F.split M).ambient_card
  have parity : (E.split M).o.isSome = (F.split M).o.isSome := r.2.1
  have h : Fintype.card (E.split M).residual = Fintype.card (F.split M).residual := r.1
  rw [parity,h] at a
  have step (i j m n t : ℕ) (x : i = 2*m+t) (y : j = 2*n+t) :
      (0 < n-m ↔ i < j) ∧ (0 < m-n ↔ j < i) := by omega
  exact step _ _ _ _ _ (by simpa only [Nat.add_assoc] using a) (by simpa only [Nat.add_assoc] using b)

theorem stable_contact_of_points (roots : HHPrimitive.Block.RootCondition k)
    (r : E.ReadPoint F M) (c : E.ResidualContact F M) :
    ((0 < E.padLeft F M ↔ Fintype.card I < Fintype.card J) ∧
      (0 < E.padRight F M ↔ Fintype.card J < Fintype.card I)) ∧
    Contact (iterate E.F (E.padLeft F M)) (iterate F.F (E.padRight F M)) :=
  ⟨E.pad_small F M r,(E.original_stable_contact F M roots r.2.1 c).2⟩

#print axioms pad_small
#print axioms stable_contact_of_points
end HigherReconstruction.ResidueDual.Node.Chart.Equation

