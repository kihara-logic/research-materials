module
public import V14.Preservation
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Proposition 8. Counting injuries, convergence and the truth table

Start at `V14Comparison.proposition8_paper` in V14/Records.lean to see the
particular matrix for the jump. Here M is arbitrary and `Detect M c`
is the result of Lemma 6 with the position slot omitted.

* Counting. A 1→0 transition forces a strict increase of the type set at
  the least odd depth d(e) ≥ e+c. Its size never exceeds exp_(d+1)(2d²).
* Convergence. `eventuallyWorks` and `lateHitSound` prove the two directions
  separately. Only the second needs Lemma 7.
* Truth table. Threshold k is reached exactly when the k-th change occurs.
  `truthTableOfChanges` applies `Paper.parity` with the bound 2g(e)+1.

The same matrix, constant and every-stage sequence are used throughout.
-/

namespace V14Audit
open HFSplit Paper Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {W : Type} {M : Matrix W} {c e t : ℕ}

/-- (8) A drop is a change of the entire existential bit. If the type sets
were equal, Lemma 7 would still supply a witness at t+1. -/
theorem eq8 (h6 : Detect M c) (h : drop M e t) :
    types (Paper.d c e) t ⊂ types (Paper.d c e) (t+1) := by
  have hm := types_mono (Paper.d c e) (Nat.le_succ t)
  obtain ⟨w,_,hw⟩ := lemma7 h6 (least_odd c e).2.1 (least_odd c e).2.2.1 h.1
  exact ⟨hm,fun hh => h.2 ⟨w,hw _ (Nat.le_succ t) (Finset.Subset.antisymm hm hh)⟩⟩

/-- Count the strict increases through any given stage. Subtract one
because the first drop already starts with a nonempty set of types. -/
theorem injury_bound (h6 : Detect M c) (e t) : count (drop M e) t ≤ g c e := by
  let r := Paper.d c e
  have aux (n) : count (drop M e) n ≤ (types r n).card - 1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [count_succ]
      split
      · rename_i h
        have inc : (types r n).card < (types r (n+1)).card := Finset.card_lt_card (eq8 h6 h)
        obtain ⟨_,hn,_,_⟩ := h.1
        have pos : 0 < (types r n).card := Finset.card_pos.mpr
          ⟨_,mem_types.mpr ⟨1,by decide,by omega,rfl⟩⟩
        omega
      · have : (types r n).card ≤ (types r (n+1)).card := Finset.card_le_card (types_mono r (Nat.le_succ n));omega
  exact (aux t).trans (Nat.sub_le_sub_right (types_bound _ _) _)

/-- Starting at zero, each rise except possibly the last is paired with
a drop. The parity of all changes equals the current bit. -/
theorem changes (M : Matrix W) (e t) :
    count (change M e) t ≤ 2*count (drop M e) t + (if J M e t then 1 else 0) ∧
    (count (change M e) t % 2 = 1 ↔ J M e t) := by
  induction t with
  | zero =>
    have hn : ¬ J M e 0 := by rintro ⟨_,h,_,_⟩;omega
    simp [count,hn]
  | succ t ih =>
    rw [count_succ,count_succ (drop M e)]
    by_cases h : J M e t <;> by_cases h' : J M e (t+1) <;>
      simp [change,drop,h,h'] at ih ⊢ <;> omega

theorem change_bound (h6 : Detect M c) (e t) : count (change M e) t ≤ limit c e := by
  have := (changes M e t).1
  have := injury_bound h6 e t
  unfold limit;split at * <;> omega

/-- Convergence needs only a finite box of triples. Take the maximum of
one entry time per positive answer. This bound need never be computed. -/
theorem eventual_agreement (h : ℕ) : ∃ b, ∀ t ≥ b, Agree h (stage t) Split := by
  let T := Finset.range h
  let F := T.biUnion fun q => T.biUnion fun n => T.image fun k => query q n k
  have stable (x) : ∃ s, Split x → stage s x := by
    by_cases hx : Split x
    · obtain ⟨s,hs⟩ := hx;exact ⟨s,fun _ => hs⟩
    · exact ⟨0,fun hh => (hx hh).elim⟩
  choose s hs using stable
  refine ⟨F.sup s,fun t ht x hq hn hk => ?_⟩
  have hx : x ∈ F := Finset.mem_biUnion.mpr ⟨Q x,Finset.mem_range.mpr hq,
    Finset.mem_biUnion.mpr ⟨N x,Finset.mem_range.mpr hn,Finset.mem_image.mpr
      ⟨K x,Finset.mem_range.mpr hk,query_decode x⟩⟩⟩
  exact ⟨fun hp => ⟨_,hp⟩,fun hp => stage_mono ((Finset.le_sup hx).trans ht) (hs x hp)⟩

theorem fixed (M : Matrix W) (e w) :
    ∃ b, ∀ t ≥ b, M.eval (stage t) e w ↔ M.eval Split e w := by
  obtain ⟨b,hb⟩ := eventual_agreement (M.P e w)
  exact ⟨b,fun t ht => M.locality _ _ _ le_rfl _ _ (hb t ht)⟩

/-- Positive direction. A final witness works at every sufficiently late
stage, once its height fits and the answers below that height are correct. -/
theorem eventuallyWorks {w : W} (hw : M.eval Split e w) :
    ∃ b, ∀ t ≥ b, works M e t w := by
  obtain ⟨b,hb⟩ := fixed M e w
  exact ⟨b+64+16*M.P e w,fun t ht => ⟨by omega,by omega,(hb t (by omega)).mpr hw⟩⟩

/-- Converse. A success after the last new type gives a genuine witness.
Use the small box from stage t even at the later stage t+b. This is where
the proof needs the same witness even as the available height grows. -/
theorem lateHitSound (h6 : Detect M c)
    (stable : ∀ u ≥ t, types (Paper.d c e) t = types (Paper.d c e) u)
    (hit : J M e t) : ∃ w, M.eval Split e w := by
  obtain ⟨w,atT,keep⟩ := lemma7 h6 (least_odd c e).2.1 (least_odd c e).2.2.1 hit
  obtain ⟨b,hb⟩ := eventual_agreement (t/16)
  have later := keep (t+b) (by omega) (stable _ (by omega))
  exact ⟨w,(M.locality e w _ atT.2.1 _ _ (hb (t+b) (by omega))).mp later.2.2⟩

theorem convergence (h6 : Detect M c) (e) :
    ∃ b, ∀ t ≥ b, J M e t ↔ ∃ w, M.eval Split e w := by
  by_cases h : ∃ w, M.eval Split e w
  · obtain ⟨w,hw⟩ := h
    obtain ⟨b,hb⟩ := eventuallyWorks hw
    exact ⟨b,fun t ht => ⟨fun _ => ⟨w,hw⟩,fun _ => ⟨w,hb t ht⟩⟩⟩
  · obtain ⟨p,hp⟩ := stabilize (Paper.d c e)
    refine ⟨p,fun t ht => ⟨lateHitSound h6 ?_,fun he => (h he).elim⟩⟩
    exact fun u hu => (hp t ht).symm.trans (hp u (ht.trans hu))

open Primrec in
theorem prChangeCount (hp : PrimrecRel (J M)) :
    Primrec₂ fun e => count (change M e) := by
  have hn : PrimrecRel fun e t => J M e (t+1) := hp.comp fst (succ.comp snd)
  apply prCount
  apply ((hp.and hn.not).or (hp.not.and hn)).of_eq
  intro a; unfold change; tauto

/-- Convert an every-stage approximation to a truth table. For each input,
choose a stage beyond both stabilization times only to prove correctness.
The algorithm asks all limit(c,e) questions without knowing either time. -/
theorem truthTableOfChanges {A : Oracle} (hp : PrimrecRel (J M))
    (bound : ∀ e t, count (change M e) t ≤ limit c e)
    (conv : ∀ e, ∃ b, ∀ t ≥ b, J M e t ↔ A e) : TruthTable A Halt := by
  apply Paper.parity (score := fun p => count (change M p.1) p.2)
    (prChangeCount hp) (prLimit c)
  intro e
  obtain ⟨z,hz⟩ := final_count (bound e)
  obtain ⟨b,hb⟩ := conv e
  let n := b+z
  refine ⟨_,bound e n,?_,⟨n,rfl⟩,(changes M e n).2.trans (hb n (by unfold n; omega))⟩
  intro t
  rcases le_total t n with h|h
  · exact countMono _ h
  · have hzn : z ≤ n := by unfold n; omega
    exact le_of_eq ((hz t (hzn.trans h)).1.trans (hz n hzn).1.symm)

/-- Abstract step instantiated in V14Audit.proposition8. -/
theorem proposition8_of_inspection {f}
    (hf : Inspects (fun e _ t => J M e t) f)
    (hp : PrimrecRel (J M))
    (hj : ∀ A e, Jump A e ↔ ∃ w, M.eval A e w) :
    TruthTable (Jump Split) Halt ∧ ¬ Turing Halt Split := by
  have h6 := fromInspection hf
  have conv (e) : ∃ b, ∀ t ≥ b, J M e t ↔ Jump Split e := by
    obtain ⟨b,hb⟩ := convergence h6 e
    exact ⟨b,fun t ht => (hb t ht).trans (hj Split e).symm⟩
  have tt := truthTableOfChanges hp (change_bound h6) conv
  exact ⟨tt,Paper.below tt⟩

theorem upper {n} (p : BF (n+1)) {f}
    (hf : Inspects (fun e _ t => J (semantic p) e t) f)
    (hp : PrimrecRel (J (semantic p)))
    (hj : ∀ A e, Jump A e ↔ ∃ w : Fin n → ℕ, p.sat (fun _ => True) A (env e w)) :
    TruthTable (Jump Split) Halt ∧ ¬ Turing Halt Split :=
  proposition8_of_inspection hf hp hj

end
end V14Audit
