module

public import HFSplit.Reduction

@[expose] public section

/-!
# The jump for the chosen numbering

Search over lengths, simulating all shorter prefixes for bounded time.
This witnesses relative enumerability in `jump_reIn`. Conversely simulate
a given relative computation on a finite string and hardwire the input
into its code (`jump_complete`). The resulting single query suffices for
any relative c.e. predicate. `Paper.jumpMono` uses this for monotonicity.
-/
namespace HFSplit
open Approx Primrec Encodable Nat.Partrec Nat.Partrec.Code Classical
noncomputable section

/-- Domains of partial functions recursive in the characteristic function of B. -/
def REIn (A B : Oracle) :=
  ∃ g : ℕ →. ℕ, TuringReducible g (chi B) ∧ ∀ x, (g x).Dom ↔ A x

variable {A B : Oracle}

/-- The finite strings can be read by the oracle, and their lengths can be
searched in increasing order. -/
theorem reIn_of_prefix {P : ℕ × List Bool → Prop} (hp : PrimrecPred P)
    (he : ∀ x, (∃ m, P (x,initial B m)) ↔ A x) : REIn A B := by
  let F (p : ℕ × List Bool) := some (decide (P p))
  have hF : Primrec F := option_some.comp hp.decide
  let d (z : Option Bool) := if z = some true then 0 else 1
  have hd : Primrec d := Primrec.ite (Primrec.eq.comp .id (Primrec.const (some true)))
    (Primrec.const 0) (Primrec.const 1)
  let test (x : ℕ) : ℕ →. Bool := fun n => Part.some (decide (P (x,initial B n)))
  refine ⟨fun x => Nat.rfind (test x),RecursiveIn.iff_nat.mpr ?_,fun x => ?_⟩
  · apply Nat.RecursiveIn.of_eq (.rfind (reads_ask (B := B) hF hd))
    intro x
    apply congrArg Nat.rfind
    funext n
    simp [Part.map_eq_map]
    rw [Nat.unpair_pair]
    by_cases h : P (x,initial B n) <;> simp [d,ask,F,test,h]
  · dsimp only
    rw [← he,Nat.rfind_dom]
    simp [test]

def within (p : ℕ × List Bool) :=
  ∃ m < p.2.length + 1, (evaln p.2.length (Denumerable.ofNat Code p.1)
    (encode (p.1,p.2.take m))).isSome = true

theorem pr_within : PrimrecPred within := by
  have e : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.1 := fst.comp fst
  have l : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.2 := snd.comp fst
  apply prExists (succ.comp (list_length.comp snd))
  exact Primrec.eq.comp (option_isSome.comp (primrec_evaln.comp (Primrec.pair
    (Primrec.pair (list_length.comp l) ((Primrec.ofNat Code).comp e))
    (Primrec.encode.comp (Primrec.pair e (list_take.comp snd l)))))) (Primrec.const true)

theorem jump_reIn (B : Oracle) : REIn (Jump B) B := by
  apply reIn_of_prefix pr_within
  intro e
  have take (m n : ℕ) (h : m ≤ n) : (initial B n).take m = initial B m := by
    simp only [initial,← List.map_take,List.take_range,min_eq_left h]
  have len (n) : (initial B n).length = n := by simp [initial]
  constructor
  · rintro ⟨n,m,hm,h⟩
    rw [len] at hm
    rw [take m n (by omega)] at h
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
    exact ⟨m,Part.dom_iff_mem.mpr ⟨y,evaln_sound hy⟩⟩
  · rintro ⟨m,hm⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hm
    obtain ⟨k,hk⟩ := evaln_complete.mp hy
    refine ⟨m+k,m,by rw [len];omega,?_⟩
    rw [len,take m (m+k) (by omega)]
    exact Option.isSome_iff_exists.mpr ⟨y,evaln_mono (by omega : k ≤ m+k) hk⟩

/-- Every oracle c.e. set reduces many-one to this presentation of the jump.
The reduction function is primitive recursive. -/
theorem jump_complete (h : REIn A B) :
    ∃ r : ℕ → ℕ, Primrec r ∧ ∀ x, Jump B (r x) ↔ A x := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨f,hf,H⟩ := simulate (RecursiveIn.iff_nat.mp hg)
  let P (p : ℕ × ℕ × List Bool) := (f (p.1,p.2.2)).isSome = true
  have hp : PrimrecPred P := Primrec.eq.comp
    (option_isSome.comp (hf.comp (Primrec.pair fst (snd.comp snd)))) (Primrec.const true)
  obtain ⟨c,hc⟩ := re_code hp.computablePred.to_re
  let r (x : ℕ) := encode (c.curry x)
  refine ⟨r,Primrec.encode.comp (primrec₂_curry.comp (Primrec.const c) .id),fun x => ?_⟩
  have test (n : ℕ) :
      (eval (Denumerable.ofNat Code (r x)) (encode (r x,initial B n))).Dom ↔
      (f (x,initial B n)).isSome = true := by
    unfold r
    rw [Denumerable.ofNat_encode,eval_curry]
    exact hc (x,encode (c.curry x),initial B n)
  rw [← he,Part.dom_iff_mem]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ((test n).mp hn)
    exact ⟨y,(H x).sound n y hy⟩
  · rintro ⟨y,hy⟩
    obtain ⟨s,hs⟩ := (H x).complete y hy
    exact ⟨s,(test s).mpr (Option.isSome_iff_exists.mpr ⟨y,hs s le_rfl⟩)⟩

theorem halt_re : REPred Halt := by
  obtain ⟨g,hg,he⟩ := jump_reIn empty
  have h : TuringReducible g (fun _ => Part.some (encode false)) := by
    rw [show chi empty = (fun _ => Part.some (encode false)) by funext i; simp [chi]] at hg
    exact hg
  exact h.partrec_of_const.dom_re.of_eq he

theorem REIn.truthTable {C : Oracle} (h : REIn A B) (ht : TruthTable (Jump B) C) :
    TruthTable A C := by
  obtain ⟨r,hr,he⟩ := jump_complete h
  obtain ⟨q,f,hq,hf,hout⟩ := ht
  refine ⟨fun x => q (r x),fun p => f (r p.1,p.2),hq.comp hr,
    hf.comp (Primrec.pair (hr.comp fst) snd),fun x => ?_⟩
  exact (hout (r x)).trans (decide_eq_decide.mpr (he x))

end
end HFSplit
