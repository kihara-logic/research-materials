module
public import NonKTrivial.BitFormula
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

open V14Audit HF14
/-!
# Lemma 12. A refinement determines the whole current string
For the type first realized at i use its characteristic sentence on U.
The bit test and this relativization share U. Its cost is one quantifier
above the larger of their depths. No numeral for i or its index is used.
The two possible bit tests also detect when an index is absent.
-/
def threshold (p : BF 5) := (core p false).depth + (core p true).depth + 2
def psi (p : BF 5) (q i : ℕ) (b : Bool) : Form 0 :=
  .ex (.conj (Form.scott (size i) (2*q) 0 []).rel (bitF p q b))

variable {U : Machine} {p : BF 5} {i j s v q : ℕ}
theorem depthPsi (h : threshold p ≤ q) (i b) : (psi p q i b).depth ≤ 2*q+1 := by
  have := Form.depth_scott (size i) (2*q) 0 []
  unfold threshold at h
  simp only [psi,bitF,Form.depth,Form.depth_rel,Form.depth_num]
  cases b <;> omega

theorem markFits (g : Graph U p) {b u} (m : marked U b q (last p q s) u) : u < size s := by
  have nz : last p q s ≠ 0 := by
    obtain ⟨a,ha,hn,_⟩ := m
    have := newPos hn
    omega
  obtain ⟨c,hc,d,hd,r⟩ := at_last nz
  obtain ⟨a,e,_,ce,de⟩ := readRecord g r
  obtain rfl := ord_strict.injective e
  have hm := mem_smaller ((column_bit _ _ _ _ _).mpr m)
  rw [ce] at hc;rw [de] at hd
  cases b
  · exact hm.trans hc
  · exact hm.trans hd

-- New q i means that i is i_j in the paper with j = cnt q (i−1).
-- Transitivity puts its domain inside the ambient structure whenever
-- it belongs to a visible column. Only the first representative of
-- the specified type can pass both tests. If the latest stage is 0
-- the word has length 0 and both tests fail.
theorem psi_iff (g : Graph U p) (hi : New q i) (s b) :
    (psi p q i b).holds s ↔ cnt q (i-1) < len (Z U p q s) ∧
      digit (Z U p q s) (cnt q (i-1)) = b := by
  have rel (j) (hj : domain j < size s) :
      (Form.scott (size i) (2*q) 0 []).rel.sat (size s) [domain j] ↔
        typ (2*q) i = typ (2*q) j := by
    have h : 2*j < 2*s := (FO.dom_lt (i:=2*j) (a:=2*s)).mp hj
    exact (Form.sat_rel _ (a:=[]) rfl (by omega : j < s)).trans (Form.sat_scott rfl rfl)
  unfold Z
  rw [(raw_free U q (last p q s)).1,index_iff hi]
  constructor
  · rintro ⟨u,hu,ht,hb⟩
    obtain ⟨j,hj,hn,rfl,bit⟩ := (bitSat g b).mp hb
    obtain rfl := fresh_inj hi hn ((rel j hu).mp ht)
    exact ⟨Nat.le_of_lt_succ hj,bit⟩
  · rintro ⟨a,e⟩
    have m : marked U b q (last p q s) (domain i) := ⟨i,Nat.lt_succ_of_le a,hi,rfl,e⟩
    have f := markFits g m
    exact ⟨_,f,(rel i f).mpr rfl,(bitSat g b).mpr m⟩

theorem word_ext {x y} (hl : len x = len y) (hb : ∀ j < len x, digit x j = digit y j) : x = y := by
  apply Nat.succ.inj
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_trichotomy i (len x) with h|h|h
  · have e := hb (len x-1-i) (by omega)
    unfold digit at e
    rw [← hl,show len x-1-(len x-1-i)=i by omega] at e
    exact e
  · subst i
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (len_lo x) (len_hi x),hl,
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (len_lo y) (len_hi y)]
  · rw [Nat.testBit_lt_two_pow (len_lt.mp h),Nat.testBit_lt_two_pow (len_lt.mp (hl ▸ h : len y < i))]

-- Transfer the actual bit b at every present j, obtaining both
-- presence and its value on the other side. Interchanging the
-- structures rules out any extra positions there.
theorem sameZ (g : Graph U p) (hq : threshold p ≤ q) (hs : 0 < s) (hv : 0 < v)
    (eq : typ (2*q+1) s = typ (2*q+1) v) : Z U p q s = Z U p q v := by
  have transfer {a b} (ha : 0 < a) (he : typ (2*q+1) a = typ (2*q+1) b)
      (j) (hj : j < len (Z U p q a)) :
      j < len (Z U p q b) ∧ digit (Z U p q b) j = digit (Z U p q a) j := by
    have e : len (Z U p q a) = cnt q (last p q a) := (raw_free ..).1
    obtain ⟨i,_,hi,rfl⟩ := index_at (e ▸ hj : j < cnt q (last p q a))
    apply (psi_iff g hi b _).mp
    apply ((typ_iff ha).mp he _ (depthPsi hq _ _)).mp
    exact (psi_iff g hi a _).mpr ⟨hj,rfl⟩
  apply word_ext
  · exact le_antisymm (le_of_not_gt fun h => (Nat.lt_irrefl _) (transfer hs eq _ h).1)
      (le_of_not_gt fun h => (Nat.lt_irrefl _) (transfer hv eq.symm _ h).1)
  · exact fun j h => (transfer hs eq j h).2.symm

def Strings (h : Optimal U) (F : ℕ → ℕ → ℕ) (b : ℕ) :=
  Primrec₂ F ∧ (∀ q, Monotone (F q)) ∧
  (∀ q, 0 < q → ∃ z, len z = number q ∧ number q ≤ complexity h z ∧
    ∃ t, ∀ s ≥ t, F q s = z) ∧
  ∀ q ≥ b, ∀ s v, 0 < s → 0 < v → typ (2*q+1) s = typ (2*q+1) v → F q s = F q v

theorem lemma12 (h : Optimal U) : ∃ F b, Strings h F b := by
  obtain ⟨p,g⟩ := graph_exists U
  refine ⟨Z U p,threshold p,(prRaw U).comp₂ .left (prLast p),
    fun q => (raw_mono U q).comp (last_mono p q),?_,fun _ hq _ _ hs hv => sameZ g hq hs hv⟩
  intro q hq
  obtain ⟨z,hl,hk,t,ht⟩ := limit h q
  obtain ⟨s,hs⟩ := unbounded g hq t
  exact ⟨z,hl,hk,s,fun v hv => ht _ (hs.trans (last_mono p q hv))⟩

