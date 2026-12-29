module
public import NonKTrivial.Approximation
@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

open V14Audit HF14
/-!
# Testing one bit
Compile the bounded matrix with the empty oracle. Every element of a
bound is smaller than the bound's Ackermann code, so the translation is
absolute in every ambient level, including the small ones.
-/
def pureForm {m k} (p : BF m) (σ : Fin m → Fin k) : Form k :=
  match p with
  | .eq i j => .eq (σ i) (σ j)
  | .mem i j => .mem (σ i) (σ j)
  | .ask .. => .bot
  | .neg f => .neg (pureForm f σ)
  | .conj f g => .conj (pureForm f σ) (pureForm g σ)
  | .exIn j f => .ex (.conj (.mem 0 (σ j).succ)
      (pureForm f (Fin.cases 0 fun i => (σ i).succ)))

theorem pureSat {m k} (p : BF m) (σ : Fin m → Fin k) {a : Env} {v : Fin m → ℕ} {M}
    (ha : ∀ i, a.getD (σ i) 0 = v i) (hv : ∀ i, v i < M) :
    (pureForm p σ).sat M a ↔ p.sat (fun _ => True) empty v := by
  induction p generalizing k a with
  | eq | mem => simp only [pureForm,Form.sat,BF.sat,ha]
  | ask => simp [pureForm,Form.sat,BF.sat,atomX,empty]
  | neg _ ih => exact not_congr (ih _ ha hv)
  | conj _ _ ih jh => exact and_congr (ih _ ha hv) (jh _ ha hv)
  | exIn j f ih =>
    simp only [pureForm,Form.sat,BF.sat,Fin.val_zero,Fin.val_succ,List.getD_cons_succ,
      List.getD_cons_zero,ha,true_and]
    apply exists_congr;intro x
    by_cases he : (v j).testBit x = true
    · have hx := (mem_smaller he).trans (hv j)
      simp only [hx,he,true_and]
      apply ih
      · intro i;cases i using Fin.cases with
        | zero => rfl
        | succ j => exact ha j
      · intro i;cases i using Fin.cases <;> simp [hx,hv]
    · simp [he]

-- The free variables in the core are [C¹,C⁰,t,x,U]. A proposed later
-- stage uses its own C⁰,C¹ and certificate but refers to the same x.
def nowF (p : BF 5) : Form 5 := .ex (pureForm p ![0,1,2,3,4])
def laterF (p : BF 5) : Form 5 := .ex (.conj (.mem 3 0)
  (.ex (.ex (.ex (pureForm p ![0,1,2,3,7])))))
def core (p : BF 5) (b : Bool) : Form 2 :=
  .ex (.ex (.ex (.conj (nowF p) (.conj (.neg (laterF p)) (.mem 4 (if b then 0 else 1))))))
def bitF (p : BF 5) (q : ℕ) (b : Bool) : Form 1 :=
  .ex (.conj (.num q 1) (core p b))
variable {s q t c d u x : ℕ} {p : BF 5} {U : Machine}

theorem nowSat (hx : x < size s) (ht : t < size s) (hc : c < size s) (hd : d < size s) :
    (nowF p).sat (size s) [d,c,t,x,u] ↔ record p s x t c d := by
  simp only [nowF,Form.sat,record,hx,ht,hc,hd,true_and]
  apply exists_congr;intro z;apply and_congr_right;intro hz
  apply pureSat (v := ![z,d,c,t,x])
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i
    · exact hz
    · exact hd
    · exact hc
    · exact ht
    · exact hx

theorem laterSat (hx : x < size s) :
    (laterF p).sat (size s) [d,c,t,x,u] ↔
      ∃ r < size s, B r t ∧ ∃ a < size s, ∃ b < size s, record p s x r a b := by
  simp only [laterF,Form.sat]
  apply exists_congr;intro r;apply and_congr_right;intro hr
  apply and_congr_right;intro _
  apply exists_congr;intro a;apply and_congr_right;intro ha
  apply exists_congr;intro b;apply and_congr_right;intro hb
  simp only [record,hx,hr,ha,hb,true_and]
  apply exists_congr;intro z;apply and_congr_right;intro hz
  apply pureSat (v := ![z,b,a,r,x])
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i
    · exact hz
    · exact hb
    · exact ha
    · exact hr
    · exact hx

theorem readRecord (g : Graph U p) (h : record p s (ord q) t c d) :
    ∃ v, t = ord v ∧ v ≠ 0 ∧ c = column U false q v ∧ d = column U true q v := by
  obtain ⟨_,_,_,_,z,_,hz⟩ := h
  obtain ⟨a,v,eq,e,_,hv,f,l⟩ := (g _ _ _ _).mp ⟨z,hz⟩
  obtain rfl := ord_strict.injective eq
  exact ⟨v,e,hv,f,l⟩

-- The negation of this test expresses maximality *inside* V_(2s).
-- Do not mention U or the desired bit in the competing record.
-- Otherwise different bits could sample different stages.
theorem laterOrd (g : Graph U p) (hx : ord q < size s) :
    (laterF p).sat (size s) [d,c,ord t,ord q,u] ↔ t < last p q s := by
  rw [laterSat hx]
  constructor
  · rintro ⟨r,_,hr,a,ha,b,hb,h⟩
    obtain ⟨v,rfl,_⟩ := readRecord g h
    obtain ⟨i,hi,e⟩ := (bit_ord _ _).mp hr
    obtain rfl := ord_strict.injective e
    exact hi.trans_le (seen_le ⟨a,ha,b,hb,h⟩)
  · intro h
    obtain ⟨a,ha,b,hb,e⟩ := at_last (Nat.ne_of_gt (Nat.zero_le t |>.trans_lt h))
    exact ⟨_,e.2.1,(bit_ord _ _).mpr ⟨_,h,rfl⟩,a,ha,b,hb,e⟩

theorem coreSat (g : Graph U p) (hx : ord q < size s) (b) :
    (core p b).sat (size s) [ord q,u] ↔ marked U b q (last p q s) u := by
  change (∃ t < size s, ∃ c < size s, ∃ d < size s,
    (nowF p).sat (size s) [d,c,t,ord q,u] ∧
    ¬(laterF p).sat (size s) [d,c,t,ord q,u] ∧
    B ([d,c,t,ord q,u].getD ((if b then 0 else 1 : Fin 5).val) 0) u) ↔ _
  constructor
  · rintro ⟨t,ht,c,hc,d,hd,e,no,bit⟩
    have r := (nowSat hx ht hc hd).mp e
    obtain ⟨v,rfl,_,rfl,rfl⟩ := readRecord g r
    have eq := le_antisymm (seen_le ⟨_,hc,_,hd,r⟩) (not_lt.mp (mt (laterOrd g hx).mpr no))
    rw [← eq,← column_bit]
    cases b <;> exact bit
  · intro h
    have nz : last p q s ≠ 0 := by
      obtain ⟨i,hi,hn,_⟩ := h
      have := newPos hn
      omega
    obtain ⟨c,hc,d,hd,r⟩ := at_last nz
    obtain ⟨v,eq,_,ce,de⟩ := readRecord g r
    obtain rfl := ord_strict.injective eq
    refine ⟨_,r.2.1,c,hc,d,hd,(nowSat hx r.2.1 hc hd).mpr r,
      fun hh => (Nat.lt_irrefl _) ((laterOrd g hx).mp hh),?_⟩
    rw [ce,de]
    cases b <;> exact (column_bit _ _ _ _ _).mpr h

theorem bitSat (g : Graph U p) (b) :
    (bitF p q b).sat (size s) [u] ↔ marked U b q (last p q s) u := by
  constructor
  · rintro ⟨x,hx,hn,e⟩
    obtain rfl := (Form.sat_num _ _ _ _ _ hx).mp hn
    exact (coreSat g hx b).mp e
  · intro h
    have nz : last p q s ≠ 0 := by
      obtain ⟨i,hi,hn,_⟩ := h
      have := newPos hn
      omega
    obtain ⟨_,_,_,_,e⟩ := at_last nz
    exact ⟨_,e.1,(Form.sat_num _ _ _ _ _ e.1).mpr rfl,(coreSat g e.1 b).mpr h⟩

