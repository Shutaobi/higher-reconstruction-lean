import D5ActualModuleSectionsGluing
import D5ActualModuleIsoOfSectionBijective
import D5ActualUnitInclusionFromGlobalSection

/-! A native sheaf-line trivialization from actual local generators.
The given line can be the true relative canonical line obtained from the
standard smooth Kähler differential model.  The six local residue generators
do not assert a global isomorphism: the proof constructs one by the actual
scheme module's sheaf condition.  This is independent of the derived upper
shriek construction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u v
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

variable {X : Scheme.{u}} {M N : X.Modules}

private theorem actualRestrictModuleMap81 (f : M ⟶ N) (V W : X.Opens) (h : W ≤ V)
    (x : chartSections V M) :
    nativeActualSectionsRestriction V W h N (f.val.app (op V) x) =
      f.val.app (op W) (nativeActualSectionsRestriction V W h M x) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE h).op x).symm

/-- Bijectivity of a given native module arrow can be checked on every
subopen of a named cover; both the injectivity and the complete lift of
an arbitrary section are proved on the actual schemes. -/
def nativeActualModuleIsoOfCoverSubopenBijective81
    (f : M ⟶ N) {I : Type v} (U : I → X.Opens) (cover : (⨆ i, U i) = ⊤)
    (h : ∀ i (V : X.Opens), V ≤ U i →
      Function.Bijective (fun x : chartSections V M => f.val.app (op V) x)) : M ≅ N := by
  apply nativeActualModuleIsoOfSectionBijective f
  intro V'
  let V : X.Opens := V'.unop
  change Function.Bijective (fun x : chartSections V M => f.val.app (op V) x)
  let W : I → X.Opens := fun i => V ⊓ U i
  let inc : ∀ i, W i ≤ V := fun _ => inf_le_left
  let toU : ∀ i, W i ≤ U i := fun _ => inf_le_right
  have hc : V ≤ ⨆ i, W i := by
    intro x hx
    have hu : x ∈ (⨆ i, U i) := by rw [cover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hu
    exact Opens.mem_iSup.mpr ⟨i, ⟨hx, hi⟩⟩
  have hb (i : I) : Function.Bijective
      (fun x : chartSections (W i) M => f.val.app (op (W i)) x) :=
    h i (W i) (toU i)
  constructor
  · intro a b hab
    apply nativeActualModuleSections_eq_of_restrictions M W V inc hc a b
    intro i
    apply (hb i).1
    change f.val.app (op (W i)) (nativeActualSectionsRestriction V (W i) (inc i) M a) =
      f.val.app (op (W i)) (nativeActualSectionsRestriction V (W i) (inc i) M b)
    calc
      _ = nativeActualSectionsRestriction V (W i) (inc i) N (f.val.app (op V) a) :=
        (actualRestrictModuleMap81 f V (W i) (inc i) a).symm
      _ = nativeActualSectionsRestriction V (W i) (inc i) N (f.val.app (op V) b) :=
        congrArg (fun z => nativeActualSectionsRestriction V (W i) (inc i) N z) hab
      _ = _ := actualRestrictModuleMap81 f V (W i) (inc i) b
  · intro y
    let a : ∀ i, chartSections (W i) M := fun i =>
      Classical.choose ((hb i).2 (nativeActualSectionsRestriction V (W i) (inc i) N y))
    have ha (i : I) : f.val.app (op (W i)) (a i) =
        nativeActualSectionsRestriction V (W i) (inc i) N y :=
      Classical.choose_spec ((hb i).2 (nativeActualSectionsRestriction V (W i) (inc i) N y))
    have compatible (i j : I) :
        nativeActualSectionsRestriction (W i) (W i ⊓ W j) inf_le_left M (a i) =
          nativeActualSectionsRestriction (W j) (W i ⊓ W j) inf_le_right M (a j) := by
      apply (h i (W i ⊓ W j) (inf_le_left.trans (toU i))).1
      change f.val.app (op (W i ⊓ W j))
          (nativeActualSectionsRestriction (W i) (W i ⊓ W j) inf_le_left M (a i)) =
        f.val.app (op (W i ⊓ W j))
          (nativeActualSectionsRestriction (W j) (W i ⊓ W j) inf_le_right M (a j))
      calc
        _ = nativeActualSectionsRestriction (W i) (W i ⊓ W j) inf_le_left N
            (f.val.app (op (W i)) (a i)) :=
          (actualRestrictModuleMap81 f (W i) (W i ⊓ W j) inf_le_left (a i)).symm
        _ = nativeActualSectionsRestriction (W i) (W i ⊓ W j) inf_le_left N
            (nativeActualSectionsRestriction V (W i) (inc i) N y) := by rw [ha i]
        _ = nativeActualSectionsRestriction V (W i ⊓ W j)
            (inf_le_left.trans (inc i)) N y :=
          (nativeActualSectionsRestriction_comp_apply V (W i) (W i ⊓ W j)
            (inc i) inf_le_left N y).symm
        _ = nativeActualSectionsRestriction (W j) (W i ⊓ W j) inf_le_right N
            (nativeActualSectionsRestriction V (W j) (inc j) N y) :=
          nativeActualSectionsRestriction_comp_apply V (W j) (W i ⊓ W j)
            (inc j) inf_le_right N y
        _ = nativeActualSectionsRestriction (W j) (W i ⊓ W j) inf_le_right N
            (f.val.app (op (W j)) (a j)) := by rw [ha j]
        _ = _ := actualRestrictModuleMap81 f (W j) (W i ⊓ W j) inf_le_right (a j)
    obtain ⟨x,hx,_⟩ := nativeActualModuleSections_glue_unique M W V inc hc a compatible
    refine ⟨x, ?_⟩
    change f.val.app (op V) x = y
    apply nativeActualModuleSections_eq_of_restrictions N W V inc hc
    intro i
    rw [actualRestrictModuleMap81, hx i, ha i]

variable (L : X.Modules) {I : Type v} (U : I → X.Opens)

/-- Exact native local generators of a genuine line.  The condition
is the standard local free rank-one basis property; it does not provide
a global morphism O→L or an isomorphism of any derived objects. -/
structure NativeActualCompatibleLineGenerators81 where
  gen : ∀ i, chartSections (U i) L
  pair : ∀ i j,
    nativeActualSectionsRestriction (U i) (U i ⊓ U j) inf_le_left L (gen i) =
      nativeActualSectionsRestriction (U j) (U i ⊓ U j) inf_le_right L (gen j)
  localBasis : ∀ i (V : X.Opens) (h : V ≤ U i),
    Function.Bijective (fun r : chartRing V => r •
      nativeActualSectionsRestriction (U i) V h L (gen i))

/-- The relative canonical form represented by compatible unit local
residues gives an actual sheaf isomorphism from the literal structure
sheaf. The resulting arrow sends 1 to those same local generators. -/
theorem nativeActualLineIsoOfCompatibleGenerators81
    (cover : (⨆ i, U i) = ⊤)
    (g : NativeActualCompatibleLineGenerators81 L U) :
    ∃ e : nativeStructureModule X ≅ L, ∀ i,
      e.hom.val.app (op (U i)) (1 : chartRing (U i)) = g.gen i := by
  obtain ⟨x,hx,_⟩ := nativeActualModuleSections_glue_unique L U (⊤ : X.Opens)
    (fun _ => le_top) cover.ge g.gen g.pair
  let f := nativeActualUnitInclusionOfSection L x
  have hbij (i : I) (V : X.Opens) (h : V ≤ U i) :
      Function.Bijective (fun a : chartSections V (nativeStructureModule X) =>
        f.val.app (op V) a) := by
    change Function.Bijective (fun a : chartRing V => f.val.app (op V) a)
    have hread : (fun a : chartRing V => f.val.app (op V) a) =
        fun a : chartRing V => a • nativeActualSectionsRestriction (U i) V h L (g.gen i) := by
      funext a
      have hs := (f.val.app (op V)).hom.map_smul a (1 : chartRing V)
      change f.val.app (op V) (a * 1) = a • f.val.app (op V) (1 : chartRing V) at hs
      rw [mul_one] at hs
      change f.val.app (op V) a = a • nativeActualSectionsRestriction (U i) V h L (g.gen i)
      rw [hs]
      change a • (nativeActualUnitInclusionOfSection L x).val.app (op V) (1 : chartRing V) = _
      rw [nativeActualUnitInclusionOfSection_reads,
        nativeActualSectionsRestriction_comp_apply (⊤ : X.Opens) (U i) V le_top h L x, hx i]
    rw [hread]
    exact g.localBasis i V h
  let e := nativeActualModuleIsoOfCoverSubopenBijective81 f U cover hbij
  refine ⟨e, ?_⟩
  intro i
  change (nativeActualUnitInclusionOfSection L x).val.app (op (U i)) (1 : chartRing (U i)) = g.gen i
  rw [nativeActualUnitInclusionOfSection_reads, hx i]

#print axioms nativeActualModuleIsoOfCoverSubopenBijective81
#print axioms nativeActualLineIsoOfCompatibleGenerators81
end HigherReconstruction.D5ActualAffine
end
