module

public import HFSplit.Degrees
public import Mathlib.Computability.TuringDegree

@[expose] public section

/-!
# Why the finite-string presentation gives ordinary Turing reducibility

Oracle-relative recursion yields a finite approximation `Tracks`. A reported
value is sound at every length and a defined computation gives that value at
all sufficiently long lengths. Simulate composition and search with bounded
resources. Conversely a relative procedure reads longer and longer true
initial segments until an answer appears. `turing_iff` then identifies
the two reducibilities, allowing `strict_iff` to express strict degree bounds.
-/
namespace HFSplit
open Primrec
noncomputable section

/-- Total characteristic function viewed as a partial function. -/
def chi (A : Oracle) (x : ℕ) : Part ℕ := Part.some (Encodable.encode (bit A x))

namespace Approx
variable {α β : Type}

/-- At every stage a returned value is correct. Every defined value is
eventually returned at all larger stages. -/
structure Tracks (u : ℕ → Option α) (p : Part α) : Prop where
  sound : ∀ n y, u n = some y → y ∈ p
  complete : ∀ y, y ∈ p → ∃ s, ∀ n ≥ s, u n = some y

theorem Tracks.const (a : α) : Tracks (fun _ => some a) (Part.some a) := by
  constructor
  · simp
  · simp

variable {u : ℕ → Option α} {p : Part α}
theorem Tracks.bind {v : ℕ → α → Option β} {q : α → Part β}
    (hu : Tracks u p) (hv : ∀ a, Tracks (fun n => v n a) (q a)) :
    Tracks (fun n => (u n).bind (v n)) (p.bind q) := by
  constructor
  · intro n y h
    obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp h
    exact Part.mem_bind_iff.mpr ⟨a,hu.sound n a ha,(hv a).sound n y hb⟩
  · intro y h
    obtain ⟨a,ha,hb⟩ := Part.mem_bind_iff.mp h
    obtain ⟨s,hs⟩ := hu.complete a ha
    obtain ⟨t,ht⟩ := (hv a).complete y hb
    refine ⟨s+t,fun n hn => ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨a,hs n (by omega),ht n (by omega)⟩

theorem Tracks.map (hu : Tracks u p) (f : α → β) :
    Tracks (fun n => (u n).map f) (p.map f) := by
  constructor
  · intro n y h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (Part.mem_map_iff _).mpr ⟨a,hu.sound n a ha,rfl⟩
  · intro y h
    obtain ⟨a,ha,rfl⟩ := (Part.mem_map_iff _).mp h
    obtain ⟨s,hs⟩ := hu.complete a ha
    exact ⟨s,fun n hn => by simp [hs n hn]⟩

/-- Search up to the length of the supplied string. The first undefined
test blocks the search, exactly as in partial minimization. -/
def stop (f : ℕ → Option Bool) (n : ℕ) :=
  (List.range n).findIdx fun j => decide (f j ≠ some false)

def search (f : ℕ → Option Bool) (n : ℕ) :=
  let j := stop f n
  if j < n ∧ f j = some true then some j else none

theorem search_iff {f n j} : search f n = some j ↔
    j < n ∧ f j = some true ∧ ∀ i < j, f i = some false := by
  have eq {k} (hk : k < n) : stop f n = k ↔
      f k ≠ some false ∧ ∀ i < k, f i = some false := by
    have hk' : k < (List.range n).length := by simpa
    unfold stop
    rw [List.findIdx_eq hk']
    simp
  constructor
  · intro h
    unfold search at h
    dsimp only at h
    split at h
    · next h' =>
      obtain rfl := Option.some.inj h
      exact ⟨h'.1,h'.2,((eq h'.1).mp rfl).2⟩
    · contradiction
  · rintro ⟨hj,ht,hf⟩
    have hs := (eq hj).mpr ⟨by simp [ht],hf⟩
    simp [search,hs,hj,ht]

theorem tracks_search {f : ℕ → ℕ → Option Bool} {g : ℕ → Part Bool}
    (h : ∀ i, Tracks (fun n => f n i) (g i)) :
    Tracks (fun n => search (f n) n) (Nat.rfind g) := by
  constructor
  · intro n j hj
    obtain ⟨_,ht,hf⟩ := search_iff.mp hj
    exact Nat.mem_rfind.mpr ⟨(h j).sound n _ ht, fun {i} hi => (h i).sound n _ (hf i hi)⟩
  · intro j hj
    obtain ⟨ht,hf⟩ := Nat.mem_rfind.mp hj
    obtain ⟨a,ha⟩ := (h j).complete true ht
    have aux : ∀ i : Fin j, ∃ b, ∀ n ≥ b, f n i = some false :=
      fun i => (h i).complete _ (hf i.isLt)
    choose b hb using aux
    refine ⟨j+1+a+Finset.univ.sup b,fun n hn => search_iff.mpr ⟨by omega,ha n (by omega),?_⟩⟩
    intro i hi
    apply hb ⟨i,hi⟩ n
    exact (Finset.le_sup (f := b) (Finset.mem_univ _)).trans (by omega)

theorem pr_search [Primcodable α] {f : α → ℕ → Option Bool} {l : α → ℕ}
    (hf : Primrec₂ f) (hl : Primrec l) : Primrec fun p => search (f p) (l p) := by
  have hs : Primrec (fun p => stop (f p) (l p)) :=
    list_findIdx (list_range.comp hl)
      (Primrec₂.mk ((Primrec.eq.comp hf (Primrec.const (some false))).not.decide))
  exact Primrec.ite ((nat_lt.comp hs hl).and
    (Primrec.eq.comp (hf.comp .id hs) (Primrec.const (some true))))
    (option_some.comp hs) (Primrec.const none)

abbrev Proc := ℕ × List Bool → Option ℕ
def Sim (B : Oracle) (g : ℕ → Part ℕ) :=
  ∃ f : Proc, Primrec f ∧ ∀ x, Tracks (fun n => f (x,initial B n)) (g x)

variable {B : Oracle}

theorem simple {f : ℕ → ℕ} (h : Primrec f) : Sim B fun x => Part.some (f x) :=
  ⟨_,option_some.comp (h.comp fst),fun x => Tracks.const (f x)⟩

theorem read : Sim B (chi B) := by
  refine ⟨fun p => p.2[p.1]?.map Encodable.encode,
    option_map (list_getElem?.comp snd fst) (Primrec.encode.comp₂ .right),fun x => ⟨?_,?_⟩⟩
  · intro n y h
    by_cases hl : x < n
    · simpa [initial,List.getElem?_range hl,chi] using h.symm
    · have he : (initial B n)[x]? = none := List.getElem?_eq_none (by simp [initial]; omega)
      simp [he] at h
  · intro y h
    obtain rfl := Part.mem_some_iff.mp h
    exact ⟨x+1,fun n hn => by simp [initial,List.getElem?_range (show x < n from hn)]⟩

theorem simulate {g} (h : Nat.RecursiveIn {chi B} g) : Sim B g := by
  induction h with
  | zero => exact simple (Primrec.const 0)
  | succ => exact simple Primrec.succ
  | left => exact simple (fst.comp unpair)
  | right => exact simple (snd.comp unpair)
  | oracle g hg => rw [Set.mem_singleton_iff.mp hg]; exact read
  | pair _ _ ha hb =>
    obtain ⟨f,hf,H⟩ := ha
    obtain ⟨g,hg,G⟩ := hb
    refine ⟨fun p => (f p).bind (fun a => (g p).map (Nat.pair a)),
      option_bind hf (Primrec₂.mk (option_map (hg.comp fst)
        (Primrec₂.natPair.comp₂ (snd.comp₂ .left) .right))),fun x => ?_⟩
    simp only [Seq.seq,Part.map_eq_map,Part.bind_map]
    exact (H x).bind fun a => (G x).map (Nat.pair a)
  | comp _ _ ha hb =>
    obtain ⟨f,hf,H⟩ := ha
    obtain ⟨g,hg,G⟩ := hb
    refine ⟨fun p => (g p).bind (fun a => f (a,p.2)),
      option_bind hg (Primrec₂.mk (hf.comp (Primrec.pair snd (snd.comp fst)))), fun x => ?_⟩
    exact (G x).bind fun a => H a
  | @prec a b _ _ ha hb =>
    obtain ⟨f,hf,H⟩ := ha
    obtain ⟨g,hg,G⟩ := hb
    let step (p : ℕ × List Bool) (r : ℕ × Option ℕ) :=
      r.2.bind fun i => g (Nat.pair p.1.unpair.1 (Nat.pair r.1 i),p.2)
    have hstep : Primrec₂ step := by
      apply Primrec₂.mk
      apply option_bind (snd.comp snd)
      apply Primrec₂.mk
      exact hg.comp (Primrec.pair (Primrec₂.natPair.comp
        (fst.comp (unpair.comp (fst.comp (fst.comp fst))))
        (Primrec₂.natPair.comp (fst.comp (snd.comp fst)) snd)) (snd.comp (fst.comp fst)))
    refine ⟨_,nat_rec' (snd.comp (unpair.comp fst))
      (hf.comp (Primrec.pair (fst.comp (unpair.comp fst)) snd)) hstep,fun x => ?_⟩
    have aux (k : ℕ) :
        Tracks (fun n => Nat.rec (f (x.unpair.1,initial B n))
          (fun j v => step (x,initial B n) (j,v)) k)
          (Nat.rec (a x.unpair.1) (fun j v => v.bind fun i =>
            b (Nat.pair x.unpair.1 (Nat.pair j i))) k) := by
      induction k with
      | zero => exact H _
      | succ k ih =>
        simp only [step]
        exact ih.bind fun i => G (Nat.pair x.unpair.1 (Nat.pair k i))
    exact aux x.unpair.2
  | rfind _ ha =>
    obtain ⟨f,hf,H⟩ := ha
    let test (p : ℕ × List Bool) (j : ℕ) :=
      (f (Nat.pair p.1 j,p.2)).map (fun x => decide (x = 0))
    have ht : Primrec₂ test := Primrec₂.mk (option_map
      (hf.comp (Primrec.pair (Primrec₂.natPair.comp (fst.comp fst) snd) (snd.comp fst)))
      (Primrec₂.mk (Primrec.eq.comp snd (Primrec.const 0)).decide))
    refine ⟨_,pr_search ht (list_length.comp snd),fun x => ?_⟩
    simp only [initial,List.length_map,List.length_range]
    exact tracks_search fun j => (H (Nat.pair x j)).map (fun v => decide (v = 0))

end Approx

open Encodable
variable {A B : Oracle}

theorem turing_of_mathlib (h : TuringReducible (chi A) (chi B)) : Turing A B := by
  obtain ⟨f,hf,H⟩ := Approx.simulate (RecursiveIn.iff_nat.mp h)
  refine ⟨fun p => (f p).bind (Encodable.decode (α := Bool)),
    option_bind hf (Primrec.decode.comp₂ .right),?_,?_⟩
  · intro x n b hb
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hb
    obtain rfl := Part.mem_some_iff.mp ((H x).sound n v hv)
    simpa using he.symm
  · intro x
    obtain ⟨s,hs⟩ := (H x).complete _ (Part.mem_some _)
    exact ⟨s,fun n hn => by simp [hs n hn]⟩

namespace Approx

/-- Total numerical functions computed by an oracle program. -/
def Reads (B : Oracle) (f : ℕ → ℕ) :=
  Nat.RecursiveIn {chi B} fun n => Part.some (f n)

variable {f g : ℕ → ℕ}

theorem ordinary (hf : Primrec f) : Reads B f := (Primrec.nat_iff.mp hf).recursiveIn

theorem Reads.comp (hf : Reads B f) (hg : Reads B g) : Reads B fun x => f (g x) :=
  Nat.RecursiveIn.of_eq (.comp hf hg) fun _ => Part.bind_some _ _

theorem Reads.pair (hf : Reads B f) (hg : Reads B g) :
    Reads B fun x => Nat.pair (f x) (g x) := by
  exact Nat.RecursiveIn.of_eq (.pair hf hg) fun _ => by simp [Seq.seq]

def appendBit (n : ℕ) :=
  encode (((Encodable.decode (α := List Bool) n.unpair.1).getD []) ++
    [(Encodable.decode (α := Bool) n.unpair.2).getD false])

theorem prAppend : Primrec appendBit :=
  Primrec.encode.comp (list_concat.comp
    (option_getD.comp (Primrec.decode.comp (fst.comp unpair)) (Primrec.const []))
    (option_getD.comp (Primrec.decode.comp (snd.comp unpair)) (Primrec.const false)))

theorem reads_initial : Reads B fun n => encode (initial B n) := by
  have hr : Reads B (fun n => encode (bit B n)) :=
    Nat.RecursiveIn.oracle (chi B) (Set.mem_singleton _)
  have step : Reads B (fun p => appendBit (Nat.pair p.unpair.2.unpair.2
      (encode (bit B p.unpair.2.unpair.1)))) :=
    (ordinary prAppend).comp ((ordinary (snd.comp (unpair.comp (snd.comp unpair)))).pair
      (hr.comp (ordinary (fst.comp (unpair.comp (snd.comp unpair))))))
  have base : Reads B (fun _ => encode ([] : List Bool)) := ordinary (Primrec.const _)
  have init : Reads B (fun p => encode (initial B p.unpair.2)) := by
    apply Nat.RecursiveIn.of_eq (.prec base step)
    intro p
    dsimp only
    generalize p.unpair = q
    obtain ⟨x,n⟩ := q
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Bind.bind,Nat.unpair_pair] at ih ⊢
      rw [ih,Part.bind_some]
      simp [appendBit,initial,List.range_succ]
  exact (init.comp (ordinary (Primrec₂.natPair.comp (Primrec.const 0) .id))).of_eq
    (fun _ => by simp)

def getAnswer (F : ℕ × List Bool → Option Bool) (n : ℕ) :=
  F (n.unpair.1,(Encodable.decode (α := List Bool) n.unpair.2).getD [])

def ask (F : ℕ × List Bool → Option Bool) (B : Oracle) (x n : ℕ) := F (x,initial B n)

theorem reads_ask {F : ℕ × List Bool → Option Bool} (hF : Primrec F)
    {d : Option Bool → ℕ} (hd : Primrec d) :
    Reads B (fun p => d (ask F B p.unpair.1 p.unpair.2)) := by
  have h : Primrec (getAnswer F) := hF.comp (Primrec.pair (fst.comp unpair)
    (option_getD.comp (Primrec.decode.comp (snd.comp unpair)) (Primrec.const [])))
  have r : Reads B (fun p => Nat.pair p.unpair.1 (encode (initial B p.unpair.2))) :=
    (ordinary (fst.comp unpair)).pair (reads_initial.comp (ordinary (snd.comp unpair)))
  apply Nat.RecursiveIn.of_eq ((ordinary (hd.comp h)).comp r)
  intro p
  simp [getAnswer,ask]

end Approx

open Approx

theorem mathlib_of_turing (h : Turing A B) : TuringReducible (chi A) (chi B) := by
  obtain ⟨F,hF,hs,ht⟩ := h
  let waitFor (v : Option Bool) := if v = none then 1 else 0
  let ans (v : Option Bool) := encode (v.getD false)
  have hw : Primrec waitFor := Primrec.ite (Primrec.eq.comp .id (Primrec.const none))
    (Primrec.const 1) (Primrec.const 0)
  have ha : Primrec ans := Primrec.encode.comp (option_getD.comp .id (Primrec.const false))
  let P (x n : ℕ) := Part.some (decide (waitFor (ask F B x n) = 0))
  have find : Nat.RecursiveIn {chi B} (fun x => Nat.rfind (P x)) := by
    apply Nat.RecursiveIn.of_eq (.rfind (reads_ask (B := B) hF hw))
    intro x
    apply congrArg Nat.rfind
    funext n
    simp [P,Part.map_eq_map]
    rw [Nat.unpair_pair]
  have witness (x) : ∃ n, n ∈ Nat.rfind (P x) := by
    obtain ⟨m,hm⟩ := ht x
    apply Part.dom_iff_mem.mp
    exact Nat.rfind_dom.mpr ⟨m,by simp [P,ask,hm m le_rfl,waitFor],fun _ => trivial⟩
  have idx : Nat.RecursiveIn {chi B} (fun x => Nat.pair x <$> Nat.rfind (P x)) := by
    apply Nat.RecursiveIn.of_eq (.pair (ordinary (B := B) Primrec.id) find)
    intro x
    simp [Seq.seq]
  apply RecursiveIn.iff_nat.mpr
  apply Nat.RecursiveIn.of_eq (.comp (reads_ask (B := B) hF ha) idx)
  intro x
  obtain ⟨n,hn⟩ := witness x
  have hok := Nat.rfind_spec hn
  cases hv : F (x,initial B n) with
  | none => simp [P,ask,hv,waitFor] at hok
  | some b =>
    simp [Part.eq_some_iff.mpr hn,Bind.bind,Part.bind_some,ask,hv,hs x n _ hv,ans,chi]

/-- On sets, the finite-string presentation agrees with mathlib reducibility. -/
theorem turing_iff : Turing A B ↔ TuringReducible (chi A) (chi B) :=
  ⟨mathlib_of_turing,turing_of_mathlib⟩

def degree (A : Oracle) : TuringDegree := Quotient.mk _ (chi A)

theorem strict_iff : Strict A B ↔ degree A < degree B := by
  rw [lt_iff_le_not_ge]
  change Strict A B ↔ TuringReducible (chi A) (chi B) ∧ ¬TuringReducible (chi B) (chi A)
  exact and_congr turing_iff (not_congr turing_iff)

end
end HFSplit
