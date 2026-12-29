module

public import HFSplit.Logic
public import HFSplit.Effective

@[expose] public section

/-!
# From Definition 1 to an enumeration, and Lemma 5

A position i ≥ 1 contributes the depth-(2q+1) code for V_(2i) to `refs t q n`
if i ≤ t and its depth-2q code equals that of n. The parameter n itself
can exceed t. Taking the image counts each refinement only once.
The query (q,n,k) gets answer yes when this count reaches k. A stage can
contain infinitely many queries. Since `prStage` decides each test, one can
dovetail over pairs of a query and a stage.

For Lemma 5 restrict all depth-d types to depth 2q+1, then retain the types
whose further restriction to 2q is the prescribed one. `low` carries this
out by moving a representative back to an earlier position. `stabilize`
gives existence of a last new type. The proof of convergence only needs existence.
-/
namespace HFSplit

def types (d t : ℕ) : Finset ℕ :=
  (Finset.range t).image fun j => typ d (j+1)

def refs (t q n : ℕ) : Finset ℕ :=
  ((Finset.range t).filter fun j => typ (2*q) (j+1) = typ (2*q) n).image
    fun j => typ (2*q+1) (j+1)

theorem mem_types {d t c} : c ∈ types d t ↔ ∃ i, 0 < i ∧ i ≤ t ∧ typ d i = c := by
  simp only [types,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨x,hx,he⟩; exact ⟨x+1,by omega,hx,he⟩
  · rintro ⟨_|i,hi,ht,he⟩
    · omega
    · exact ⟨i,ht,he⟩

theorem mem_refs {t q n c} : c ∈ refs t q n ↔
    ∃ i, 0 < i ∧ i ≤ t ∧ typ (2*q) i = typ (2*q) n ∧ typ (2*q+1) i = c := by
  simp only [refs,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨x,⟨hx,h⟩,he⟩; exact ⟨x+1,by omega,hx,h,he⟩
  · rintro ⟨_|i,hi,ht,h,he⟩
    · omega
    · exact ⟨i,⟨ht,h⟩,he⟩

theorem types_mono (d : ℕ) {t u} (h : t ≤ u) : types d t ⊆ types d u := by
  intro c hc
  obtain ⟨i,hi,ht,he⟩ := mem_types.mp hc
  exact mem_types.mpr ⟨i,hi,ht.trans h,he⟩

theorem refs_mono {t u} (h : t ≤ u) (q n) : refs t q n ⊆ refs u q n := by
  intro c hc
  obtain ⟨i,hi,ht,hq,he⟩ := mem_refs.mp hc
  exact mem_refs.mpr ⟨i,hi,ht.trans h,hq,he⟩

theorem types_bound (d t) : (types d t).card ≤ cap d := by
  rw [← Finset.card_range (cap d)]
  apply Finset.card_le_card
  intro c h
  obtain ⟨i,_,_,rfl⟩ := mem_types.mp h
  exact Finset.mem_range.mpr (typ_lt _ _)

theorem types_restrict {t u r d} (h : types d t = types d u) (hr : r ≤ d) :
    types r t = types r u := by
  have sub {s v} (hh : types d s = types d v) : types r s ⊆ types r v := by
    intro c hc
    obtain ⟨i,hi,his,rfl⟩ := mem_types.mp hc
    have hm : typ d i ∈ types d v := hh ▸ mem_types.mpr ⟨i,hi,his,rfl⟩
    obtain ⟨j,hj,hjv,he⟩ := mem_types.mp hm
    exact mem_types.mpr ⟨j,hj,hjv,restrict hj hr he⟩
  exact Finset.Subset.antisymm (sub h) (sub h.symm)

theorem low {t u q d} (htu : t ≤ u) (ht : types d t = types d u)
    (hd : 2*q+1 ≤ d) (n) : refs t q n = refs u q n := by
  have htypes := types_restrict ht hd
  apply Finset.Subset.antisymm (refs_mono htu _ _)
  intro c hc
  obtain ⟨i,hi,hu,hq,rfl⟩ := mem_refs.mp hc
  have h : typ (2*q+1) i ∈ types (2*q+1) t := htypes.symm ▸ mem_types.mpr ⟨i,hi,hu,rfl⟩
  obtain ⟨j,hj,hjt,he⟩ := mem_types.mp h
  exact mem_refs.mpr ⟨j,hj,hjt,(restrict hj (Nat.le_succ _) he).trans hq,he⟩

/-- A finite upper bound on the range implies that some stage sees all values. -/
theorem stabilize (d) : ∃ t, ∀ u ≥ t, types d t = types d u := by
  classical
  let S := (Finset.range (cap d + 1)).filter (fun k => ∃ t, (types d t).card = k)
  have h : S.Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (types_bound d 0)),0,rfl⟩⟩
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image id h
  obtain ⟨t,rfl⟩ := (Finset.mem_filter.mp hk).2
  exact ⟨t,fun u hu => Finset.eq_of_subset_of_card_le (types_mono d hu)
    (hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (types_bound d u)),u,rfl⟩))⟩

/-- Positive triples are represented by zero-based coordinates, paired twice. -/
def Q (x : ℕ) := x.unpair.1 + 1
def N (x : ℕ) := x.unpair.2.unpair.1 + 1
def K (x : ℕ) := x.unpair.2.unpair.2 + 1
def query (q n k : ℕ) := Nat.pair (q-1) (Nat.pair (n-1) (k-1))

theorem decode_query {q n k} (hq : 0 < q) (hn : 0 < n) (hk : 0 < k) :
    Q (query q n k) = q ∧ N (query q n k) = n ∧ K (query q n k) = k := by
  simp [Q,N,K,query,Nat.sub_add_cancel hq,Nat.sub_add_cancel hn,Nat.sub_add_cancel hk]

def stage (t x : ℕ) := K x ≤ (refs t (Q x) (N x)).card
def Split (x : ℕ) := ∃ t, stage t x

/-- Definition 1, directly in terms of agreement on sentences. -/
def Witnesses (q n k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ Same (2*q) (f i) n) ∧
    ∀ i j, i ≠ j → ¬ Same (2*q+1) (f i) (f j)

theorem split_iff (x) : Split x ↔ Witnesses (Q x) (N x) (K x) := by
  constructor
  · rintro ⟨t,ht⟩
    let R := refs t (Q x) (N x)
    let e := (Finset.equivFinOfCardEq (s := R) rfl).symm
    let g := fun i : Fin (K x) => e (Fin.castLE ht i)
    have hg (i) := mem_refs.mp (g i).property
    choose f hf using hg
    refine ⟨f,fun i => ⟨(hf i).1,(typ_iff (hf i).1).mp (hf i).2.2.1⟩,?_⟩
    intro i j hne he
    have h := (typ_iff (hf i).1).mpr he
    rw [(hf i).2.2.2,(hf j).2.2.2] at h
    exact hne (Fin.ext (congrArg (@Fin.val R.card) (e.injective (Subtype.ext h))))
  · rintro ⟨f,hf,hd⟩
    let t := Finset.univ.sup f
    let R := refs t (Q x) (N x)
    let g (i : Fin (K x)) : R := ⟨typ (2*Q x+1) (f i), mem_refs.mpr
      ⟨f i,(hf i).1,Finset.le_sup (Finset.mem_univ i),(typ_iff (hf i).1).mpr (hf i).2,rfl⟩⟩
    have hinj : Function.Injective g := by
      intro i j h
      by_contra hne
      exact hd i j hne ((typ_iff (hf i).1).mp (congrArg Subtype.val h))
    refine ⟨t,?_⟩
    change K x ≤ R.card
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g hinj

theorem stage_mono {t u x} (h : t ≤ u) (hx : stage t x) : stage u x :=
  le_trans hx (Finset.card_le_card (refs_mono h _ _))

open Primrec

theorem prCard {α : Type} [Primcodable α] {S : α → Finset ℕ} {b : α → ℕ}
    (hb : Primrec b) (hs : ∀ x, ∀ i ∈ S x, i < b x)
    (hp : PrimrecRel fun x i => i ∈ S x) : Primrec fun x => (S x).card := by
  classical
  let f (x : α) (i : ℕ) := decide (i ∈ S x)
  have hf : Primrec₂ f := PrimrecPred.decide hp
  have hh : Primrec fun x => ((List.range (b x)).filter (f x)).length := by
    have H := listFilterMap (list_range.comp hb) (g := fun x i => if f x i then some i else none)
      (Primrec.ite (Primrec.eq.comp hf (const true)) (option_some.comp snd) (const none))
    apply (list_length.comp H).of_eq
    intro x
    suffices ∀ l : List ℕ, l.filterMap (fun i => if f x i then some i else none) =
        l.filter (f x) by rw [this]
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => cases ha : f x a <;> simp [List.filter,ha,ih]
  apply hh.of_eq
  intro x
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter (f x))]
  congr 1
  ext i
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range,f,decide_eq_true_eq]
  exact and_iff_right_of_imp (hs x i)

theorem prTypes : Primrec₂ fun d t => (types d t).card := by
  apply prCard (S := fun p : ℕ × ℕ => types p.1 p.2) (prCap.comp fst)
  · intro p c hc
    obtain ⟨i,_,_,rfl⟩ := mem_types.mp hc
    exact typ_lt _ _
  · simp only [PrimrecRel, types, Finset.mem_image,Finset.mem_range]
    apply prExists (snd.comp fst)
    exact Primrec.eq.comp (prTyp.comp (fst.comp (fst.comp fst)) (succ.comp snd)) (snd.comp fst)

theorem prRefs : Primrec fun p : ℕ × ℕ × ℕ => (refs p.1 p.2.1 p.2.2).card := by
  apply prCard (S := fun p : ℕ × ℕ × ℕ => refs p.1 p.2.1 p.2.2)
    (prCap.comp (succ.comp (nat_mul.comp (const 2) (fst.comp snd))))
  · intro p c hc
    obtain ⟨i,_,_,_,rfl⟩ := mem_refs.mp hc
    exact typ_lt _ _
  · simp only [PrimrecRel, refs, Finset.mem_image,Finset.mem_filter,Finset.mem_range, and_assoc]
    apply prExists (fst.comp fst)
    have d : Primrec fun p : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.1.2.1 :=
      nat_mul.comp (const 2) (fst.comp (snd.comp (fst.comp fst)))
    exact (Primrec.eq.comp (prTyp.comp d (succ.comp snd))
      (prTyp.comp d (snd.comp (snd.comp (fst.comp fst))))).and
      (Primrec.eq.comp (prTyp.comp (succ.comp d) (succ.comp snd)) (snd.comp fst))

theorem prQ : Primrec Q := succ.comp (fst.comp unpair)
theorem prN : Primrec N := succ.comp (fst.comp (unpair.comp (snd.comp unpair)))
theorem prK : Primrec K := succ.comp (snd.comp (unpair.comp (snd.comp unpair)))
theorem prStage : PrimrecRel stage := by
  have h : Primrec fun p : ℕ × ℕ => (p.1,Q p.2,N p.2) :=
    Primrec.pair fst (Primrec.pair (prQ.comp snd) (prN.comp snd))
  have h' := prRefs.comp h
  have H := nat_le.comp (prK.comp (snd (α := ℕ))) h'
  exact H.of_eq (fun _ => Iff.rfl)

theorem split_ce : REPred Split :=
  reExists (p := fun x t => stage t x) (prStage.comp snd fst)

end HFSplit
