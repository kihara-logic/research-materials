module
public import NonKTrivial.Optimal
public import NonKTrivial.Main

@[expose] public section
/-!
# The complexity of initial segments (v15, Section 6)

Read this module independently of the degree proof. The common objects
are finite type codes, their Scott–Hintikka formulas, the enumeration
of refinements and bounded formulas over HF. We need no jump bound
and no impossibility theorem for predictors.

* Complexity defines the conventions for words and prefix-free machines.
  Optimal constructs an optimal machine, so quantification over optimal
  machines is nonvacuous. The letter K already names a query coordinate
  in HFSplit. We write `complexity h` for K relative to optimality proof h.
* TypeCount proves q ≤ N_q by chains. Incompressible takes the least
  as yet unseen word at each current length. Approximation puts the first
  occurrences of the types into two sets according to the bits. It waits
  for the greatest stage whose pair is witnessed in the current universe.
* BitFormula translates that common choice into membership logic.
  StringLemma proves Lemma 12. All indices in a word use the same stage.
  The monotone words stabilize at a word requiring at least N_q bits.
* Recovery encodes the first representative of one recurrent type in
  the length using only its discovery index and q as advice. From the
  initial segment one finds when all its refinements have appeared.
  A later occurrence of the limit word must already have its refinement
  represented by then. Monotonicity forces the limit at that stopping time.
* Main proves Proposition 13 and unbounded excess over the length cost.
-/
namespace NK
open HFSplit Classical
def KTrivial (A : ℕ → Prop) := Trivial optimal A

theorem compare {U M} (h : Optimal U) (g : Optimal M) :
    ∃ c, ∀ x, complexity h x ≤ complexity g x + c := by
  obtain ⟨c,hc⟩ := h M
  refine ⟨c,fun x => ?_⟩
  obtain ⟨p,u,hp,e⟩ := Nat.find_spec (total g x)
  obtain ⟨r,v,hr,l⟩ := hc p x u hp
  rw [e] at l
  exact (upper h hr).trans l

theorem invariant {U} (h : Optimal U) (A) : KTrivial A ↔ Trivial h A := by
  obtain ⟨d,hd⟩ := compare optimal h
  obtain ⟨c,hc⟩ := compare h optimal
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b+c+d,fun m => ?_⟩
    have := hc (initial A m)
    have := hb m
    have := hd m
    omega
  · rintro ⟨b,hb⟩
    refine ⟨b+c+d,fun m => ?_⟩
    have := hd (initial A m)
    have := hb m
    have := hc m
    omega

theorem conclusion : ¬ KTrivial Split := nonKTrivial optimal
end NK
