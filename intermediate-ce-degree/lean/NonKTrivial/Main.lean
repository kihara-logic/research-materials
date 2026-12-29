module
public import NonKTrivial.Recovery
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-!
# Proposition 13
Constants are fixed once, before q. The recurrent class need not be
found effectively. Its first representative x can be described by the
index of that class among the number(q) classes in order of discovery.
Recovery uses only the output string, including its length. In particular
there is no charge for x on the lower-bound side of the inequality.
-/
variable {U : Machine}
def Estimates (h : Optimal U) (A : ℕ → Prop) :=
  ∃ c b : ℕ, ∀ q ≥ b, ∃ m, complexity h m ≤ 4 * Nat.log 2 (number q + 1) + c ∧
    number q ≤ complexity h (initial A m) + c

theorem proposition13 (h : Optimal U) : Estimates h Split := by
  obtain ⟨F,b,hf⟩ := lemma12 h
  obtain ⟨c,hc⟩ := smallWidth h
  obtain ⟨d,hd⟩ := decodeCost hf
  refine ⟨max c d,b+1,fun q hq => ?_⟩
  obtain ⟨x,hx,hr⟩ := recurrent_first q
  obtain ⟨r,ht,hk⟩ := recover hf (q:=q) (by omega) (by omega) (newPos hx) hr
  exact ⟨width q x,(hc q x hx).trans (Nat.add_le_add_left (le_max_left ..) _),
    hk.trans ((hd _ r ht).trans (Nat.add_le_add_left (le_max_right ..) _))⟩

theorem growth {r : ℕ} (h : 5 ≤ r) : 5*r ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ];omega

-- To beat a putative constant k, take q at least 2^(2c+k+6).
-- Then the logarithm r of N_q+1 is large and 5r ≤ 2^r ≤ N_q+1.
theorem excess {h : Optimal U} {A} (e : Estimates h A) (k : ℕ) :
    ∃ m, complexity h m + k < complexity h (initial A m) := by
  obtain ⟨c,b,hb⟩ := e
  let q := b+2^(2*c+k+6)
  obtain ⟨m,hm,hi⟩ := hb q (Nat.le_add_right ..)
  have a : 2*c+k+6 ≤ len (number q) := by
    apply le_of_not_gt
    intro hh
    have := len_lt.mp hh
    have := lower q
    unfold q at *
    omega
  have g := (growth (r:=len (number q)) (by omega)).trans (len_lo _)
  change complexity h m ≤ 4*len (number q)+c at hm
  exact ⟨m,by omega⟩

theorem nonKTrivial (h : Optimal U) : ¬Trivial h Split := by
  rintro ⟨k,hk⟩
  obtain ⟨m,hm⟩ := excess (proposition13 h) k
  exact (hk m).not_gt hm

