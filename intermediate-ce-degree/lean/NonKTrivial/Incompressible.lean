module
public import NonKTrivial.TypeCount
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-!
# Lemma 12, first approximation
Use the time certificate of the machine as a stage bound. Each shorter
program excludes at most one output, even if many certificates work.
The least remaining rank has the desired length and can only increase.
After the length stabilizes we take a maximum of attained ranks. Any
shorter description of that maximum would eventually exclude it.
-/
variable (U : Machine)
def free (n t y : ℕ) := len y = n ∧ ¬ ∃ p < 2^n-1, ∃ u < t+1, U.test p y u
def raw (q t : ℕ) := least (free U (cnt q t) t) (2^(cnt q t+1))
theorem prRaw : Primrec₂ (raw U) := by
  change Primrec fun w : ℕ × ℕ => raw U w.1 w.2
  unfold raw free
  apply prLeast (prPow.comp (succ.comp prCnt))
  apply (Primrec.eq.comp (prLen.comp snd) (prCnt.comp (fst.comp fst) (snd.comp fst))).and
  apply PrimrecPred.not
  apply prExists (nat_sub.comp (prPow.comp (prCnt.comp (fst.comp fst) (snd.comp fst))) (const 1))
  apply prExists (succ.comp (snd.comp (fst.comp fst)))
  exact U.pr.comp (Primrec.pair (snd.comp fst) (Primrec.pair (snd.comp (fst.comp fst)) snd))

-- Rank 2^n−1+i is word i of length n. If all were excluded,
-- choosing a program for each would inject Fin (2^n) into Fin (2^n−1).
-- For a clocked program, a certificate u ≤ t means halting by t.
theorem raw_free (q t) : free U (cnt q t) t (raw U q t) := by
  let n := cnt q t
  let y (i : Fin (2^n)) := 2^n-1+i.val
  have hl (i) : len (y i) = n := by
    have := Nat.two_pow_pos n
    unfold y len
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ];omega
  suffices ∃ i, free U n t (y i) by
    obtain ⟨i,h⟩ := this
    exact least_ok (show y i < 2^(n+1) by unfold y;rw [pow_succ];omega) h
  by_contra! hn
  have hits (i) : ∃ p : Fin (2^n-1), ∃ u, U.test p.val (y i) u := by
    have e : ∃ p < 2^n-1, ∃ u < t+1, U.test p (y i) u :=
      by_contra fun h => hn i ⟨hl i,h⟩
    obtain ⟨p,hp,u,_,a⟩ := e
    exact ⟨⟨p,hp⟩,u,a⟩
  choose f g hg using hits
  have inj : Function.Injective f := by
    intro i j e
    have h := hg i
    rw [e] at h
    have := U.unique h (hg j)
    unfold y at this
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fin] at this
  have := Nat.two_pow_pos n
  omega

theorem raw_mono (q) : Monotone (raw U q) := by
  intro s t h
  obtain ⟨a,_⟩ := raw_free U q s
  obtain ⟨b,hb⟩ := raw_free U q t
  rcases (inc q h).eq_or_lt with e|e
  · apply least_le (P := free U (cnt q s) s)
    refine ⟨b.trans e.symm,?_⟩
    rintro ⟨p,hp,u,hu,hv⟩
    rw [e] at hp
    exact hb ⟨p,hp,u,by omega,hv⟩
  · by_contra! lt
    have : len (raw U q t) ≤ len (raw U q s) := Nat.log_mono_right (Nat.succ_le_succ lt.le)
    omega

theorem limit {M : Machine} (h : Optimal M) (q) :
    ∃ z, len z = number q ∧ number q ≤ complexity h z ∧
      ∃ t, ∀ v ≥ t, raw M q v = z := by
  let S := (Finset.range (2^(number q+1))).filter fun y => ∃ s, raw M q s = y
  have mem (s) : raw M q s ∈ S := by
    have hl := (raw_free M q s).1
    have hh := len_lt.mp (show len (raw M q s) < number q+1 by rw [hl];exact Nat.lt_succ_of_le (boundCnt _ _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),s,rfl⟩
  obtain ⟨z,hz,hm⟩ := S.exists_max_image _root_.id ⟨_,mem 0⟩
  obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hz).2
  have late (t) (ht : s ≤ t) : raw M q t = z :=
    le_antisymm (hm _ (mem t)) (hs ▸ raw_mono M q ht)
  have a := (raw_free M q (s+stop q)).1
  rw [late _ (by omega),fixed (by omega)] at a
  refine ⟨z,a,?_,s,late⟩
  obtain ⟨p,u,hp,e⟩ := Nat.find_spec (total h z)
  change len p = complexity h z at e
  by_contra! lt
  have b := len_lt.mp (e.trans_lt lt)
  have hh := (raw_free M q (s+stop q+u)).2
  rw [late _ (by omega),fixed (by omega)] at hh
  exact hh ⟨p,by omega,u,by omega,hp⟩

