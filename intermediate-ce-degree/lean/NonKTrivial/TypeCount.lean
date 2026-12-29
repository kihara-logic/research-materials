module
public import NonKTrivial.Complexity
public import V14.Rows
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

open V14Audit
/-!
# Counting types without an effective stopping time
The finite counts cnt q t increase by at most one. New q i singles out
exactly the representatives at first appearance. Their indices are the
previous counts, so no choice of a numbering depends on the final stage.
-/
def cnt (q t) := (types (2*q) t).card
theorem prCnt : Primrec₂ cnt := prTypes.comp₂ (nat_mul.comp₂ (.const 2) .left) .right
theorem inc (q) : Monotone (cnt q) := fun _ _ h => Finset.card_le_card (types_mono _ h)
theorem zero (q) : cnt q 0 = 0 := by simp [cnt,types]
def stop (q) := Nat.find (stabilize (2*q))
def number (q) := cnt q (stop q)
theorem fixed {q s} (h : stop q ≤ s) : cnt q s = number q :=
  congrArg Finset.card (Nat.find_spec (stabilize (2*q)) s h).symm
theorem boundCnt (q s) : cnt q s ≤ number q := by
  rcases le_total s (stop q) with h|h
  · exact inc q h
  · exact (fixed h).le

-- A descending chain with n edges below the newest variable.
def path : (n k : ℕ) → Form (k+1)
  | 0,_ => .neg .bot
  | n+1,k => .ex (.conj (.mem 0 1) (path n (k+1)))
theorem depthPath (n k) : (path n k).depth = n := by
  induction n generalizing k <;> simp_all [path,Form.depth]
theorem pathFits {n M} (h : ord n < M) (k a) :
    (path n k).sat M (ord n :: a) := by
  induction n generalizing k a with
  | zero => exact fun x => x.elim
  | succ n ih =>
    have e := (bit_ord_succ n (ord n)).mpr (.inr rfl)
    have lt := (mem_smaller e).trans h
    exact ⟨_,lt,e,ih lt _ _⟩
theorem pathLarge {n M k x a} (h : (path n k).sat M (x::a)) : ¬x < level n := by
  induction n generalizing k x a with
  | zero => exact Nat.not_lt_zero x
  | succ n ih =>
    obtain ⟨y,_,hy,hp⟩ := h
    exact fun hx => ih hp (down hx hy)

-- Quantify the top, then descend 2i times. At position i the last
-- point would lie in V₀. In every later structure the ordinals from
-- 0 through 2i give a chain. Its depth 2i+1 suffices when i < q.
theorem distinguish {q i j} (hi : 0 < i) (h : i < j) (hb : i < q) :
    typ (2*q) i ≠ typ (2*q) j := by
  intro eq
  have a := (typ_iff hi).mp eq (.ex (path (2*i) 0))
    (by rw [Form.depth,depthPath];omega)
  have b : ord (2*i) < size j := ord_lt (by omega : 2*i < 2*j)
  obtain ⟨x,hx,hp⟩ := a.mpr ⟨_,b,pathFits b _ _⟩
  exact pathLarge hp hx

theorem lower (q) : q ≤ number q := by
  have h : cnt q q = q := by
    unfold cnt types
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj eq
    simp only [Finset.mem_coe,Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with lt|e|lt
    · exact (distinguish (q:=q) (i:=i+1) (j:=j+1) (by omega) (by omega) (by omega) eq).elim
    · exact e
    · exact (distinguish (q:=q) (i:=j+1) (j:=i+1) (by omega) (by omega) (by omega) eq.symm).elim
  exact h.ge.trans (boundCnt q q)

def New (q i) := cnt q (i-1) < cnt q i
theorem newPos {q i} (h : New q i) : 0 < i := by unfold New at h; by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at h
theorem step (q i) : cnt q (i+1) = if typ (2*q) (i+1) ∈ types (2*q) i then cnt q i else cnt q i + 1 := by
  have e : types (2*q) (i+1) = insert (typ (2*q) (i+1)) (types (2*q) i) := by
    simp [types,Finset.range_add_one]
  unfold cnt
  rw [e]
  split
  · rw [Finset.insert_eq_of_mem ‹_›]
  · exact Finset.card_insert_of_notMem ‹_›
theorem new_iff {q i} (hi : 0 < i) : New q i ↔ typ (2*q) i ∉ types (2*q) (i-1) := by
  cases i with
  | zero => omega
  | succ i => unfold New;rw [Nat.succ_sub_one,step];split <;> simp_all
theorem fresh_inj {q i j} (hi : New q i) (hj : New q j) (eq : typ (2*q) i = typ (2*q) j) : i=j := by
  have a := newPos hi
  have b := newPos hj
  rcases lt_trichotomy i j with h|h|h
  · exact ((new_iff b).mp hj (mem_types.mpr ⟨i,a,by omega,eq⟩)).elim
  · exact h
  · exact ((new_iff a).mp hi (mem_types.mpr ⟨j,b,by omega,eq.symm⟩)).elim

theorem index_at {q t j} (h : j < cnt q t) :
    ∃ i ≤ t, New q i ∧ cnt q (i-1) = j := by
  induction t with
  | zero => rw [zero] at h;omega
  | succ t ih =>
    by_cases e : j < cnt q t
    · obtain ⟨i,a,b⟩ := ih e
      exact ⟨i,by omega,b⟩
    have b : cnt q (t+1) ≤ cnt q t+1 := by rw [step];split <;> omega
    exact ⟨t+1,le_rfl,by unfold New;rw [Nat.succ_sub_one];omega,by rw [Nat.succ_sub_one];omega⟩
theorem index_iff {q i} (h : New q i) (t) : cnt q (i-1) < cnt q t ↔ i ≤ t := by
  unfold New at h
  exact ⟨fun a => by by_contra! e;exact (inc q (show t ≤ i-1 by omega)).not_gt a,
    fun a => h.trans_le (inc q a)⟩
theorem recurrent_first (q) : ∃ x, New q x ∧ Recurrent (2*q) x := by
  obtain ⟨n,hn,hr⟩ := recurrent_exists (2*q)
  have ex : ∃ x, 0 < x ∧ typ (2*q) x = typ (2*q) n := ⟨n,hn,rfl⟩
  obtain ⟨a,b⟩ := Nat.find_spec ex
  refine ⟨_,(new_iff a).mpr ?_,fun t => ?_⟩
  · intro hm
    obtain ⟨i,hi,hl,he⟩ := mem_types.mp hm
    have := Nat.find_min' ex ⟨hi,he.trans b⟩
    omega
  · obtain ⟨s,hs,he⟩ := hr t
    exact ⟨s,hs,b.trans he⟩

