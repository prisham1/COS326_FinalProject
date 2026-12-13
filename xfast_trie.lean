/-
# x-fast trie, Step 1: per-level prefix tables

## Model
A *w-bit key* is a 'List Bool' (most significant bit first).
A *prefix of length n* of key k is 'pre n k' (the first n bits of k).

An x-fast trie on a key set S stores, for every level n = 0, 1,...,w, a
hash table holding the length-n prefixes of every key in S. Each such prefix
is exactly a trie node on level n, so *the tables ARE the trie nodes.*

table n S = the list of length-n prefixes of the keys in S

'Has p l' is membership in a list, so 'Has p (table n S)' is a hash-table
lookup of prefix p on level n (which is exactly the operation performed
repeatedly when binarys earch over the levels to find the LCA).

-/

namespace XFast

/-! ## Defintions -/

def len {α : Type} (l : List α) : Nat :=
  match l with
  | [] => 0
  | _ :: tl => 1 + len tl

-- Has x l : x occurs in l (list memership as a recursive predicate)
def Has {α : Type} (x : α) (l : List α) : Prop :=
  match l with
  | [] => False
  | y :: ys => x = y ∨ Has x ys

-- pre n k : the first n bits of k (prefix of length n of key k)
def pre (n: Nat) (k : List Bool) : List Bool :=
  match n, k with
  | 0, _ => []
  | _ + 1, [] => []
  | m + 1, b :: bs => b :: pre m bs

-- table n S: level n of the trie equivalent to the length-n prefix of each key in S
def table (n: Nat) (S : List (List Bool)) : List (List Bool) :=
  match S with
  | [] => []
  | k :: ks => pre n k :: table n ks

-- total w S : number of entries in levels w, w-1, ..., 0 together
def total (w : Nat) (S : List (List Bool)) : Nat :=
  match w with
  | 0 => len (table 0 S)
  | m + 1 => len (table (m + 1) S) + total m S

-- insertion of a key into the set of keys
def insert (k : List Bool) (S : List (List Bool)): List (List Bool) :=
  k :: S

/- ## Characteristic lemma (each one is proved by rfl, follow directly from Definitions above) -/

theorem len_nil {α : Type} : len ([] : List α) = 0 := by rfl
theorem len_cons {α : Type} (hd : α) (tl : List α) :
    len (hd :: tl) = 1 + len tl := by rfl

theorem has_nil {α : Type} (x : α) : Has x [] = False := by rfl
theorem has_cons {α : Type} (x y : α) (ys : List α) :
    Has x (y :: ys) = (x = y ∨ Has x ys) := by rfl

theorem pre_zero (k : List Bool) : pre 0 k = [] := by rfl
theorem pre_succ_nil (n : Nat) : pre (n + 1) [] = [] := by rfl
theorem pre_succ_cons (n : Nat) (b : Bool) (bs : List Bool) :
    pre (n + 1) (b :: bs) = b :: pre n bs := by rfl

theorem table_nil (n : Nat) : table n [] = [] := by rfl
theorem table_cons (n : Nat) (k : List Bool) (ks : List (List Bool)) :
    table n (k :: ks) = pre n k :: table n ks := by rfl

theorem total_zero (S : List (List Bool)) : total 0 S = len (table 0 S) := by rfl
theorem total_succ (m : Nat) (S : List (List Bool)) :
    total (m + 1) S = len (table (m + 1) S) + total m S := by rfl

theorem insert_def (k : List Bool) (S : List (List Bool)) : insert k S = k :: S := by rfl

/-! ## Prefixes of prefixes -/

theorem pre_nil (n: Nat) : pre n [] = [] := by
  cases n with
  | zero => rfl
  | succ m => rfl

-- taking j bits of the first n bits is the same as taking j bits, when j ≤ n
theorem pre_pre (k : List Bool):
    ∀ (j n : Nat), j ≤ n -> pre j (pre n k) = pre j k := by
    induction k with
    | nil =>
      intro j n hjn
      rw [pre_nil n]
    | cons b bs ih =>
    -- ih : ∀ j n, j ≤ n -> pre j (pre n bs) = pre j bs
    intro j n hjn
    cases j with
    | zero => rfl
    | succ j' =>
      cases n with
      | zero =>
      -- hjn: j' + 1 ≤ 0 is impossible
      -- Prove Not hjn which is false -> can prove anything from false (i.e. false elim)
        exact False.elim (Nat.not_succ_le_zero j' hjn)
      | succ m =>
        rw [pre_succ_cons m b bs, pre_succ_cons j' b (pre m bs), pre_succ_cons j' b bs]
        have h : pre j' (pre m bs) = pre j' bs := ih j' m (Nat.le_of_succ_le_succ hjn)
        -- (Nat.le_of_succ_le_succ hjn) removes the succ of 1 i.e. j' +1 ≤ m + 1 → j' ≤ m
        rw[h]

/-! ## Lookup is correct -/

-- A prefix found in level n's table comes from some key of S.
theorem table_sound (n : Nat) (p : List Bool) (S : List (List Bool)) :
  Has p (table n S) -> ∃ (k : List Bool), Has k S ∧ pre n k = p := by
  induction S with
  | nil =>
    intro h
    rw[table_nil, has_nil] at h
    contradiction
  | cons k ks ih =>
  -- ih : Has p (table ks) -> ∃ k', Has k' ks ^ pre n k' = p
    intro h
    rw[table_cons, has_cons] at h
     -- h : p = pre n k ∨ Has p (table n ks)
    obtain h1 | h2 := h
    · refine ⟨k, ?_, ?_⟩
      · rw[has_cons]
        left
        rfl
      · exact h1.symm
    · obtain ⟨k', hk', hp⟩ := ih h2
      -- This is as the ih is a function that expects a proof as input
      refine ⟨k', ?_, hp⟩
      rw[has_cons]
      right
      exact hk'

-- The length-n prefix of every key of S is found in level n's table
-- This and the previous theorem prove opposite directions
-- Needed to show the table contains EXACTLY the prefixed that should be there -- i.e. soundness of the table

theorem table_complete (n: Nat) (p : List Bool) (S : List (List Bool)) :
    (∃ (k : List Bool), Has k S ∧ pre n k = p) -> Has p (table n S) := by
    induction S with
    | nil =>
      intro h
      obtain ⟨k, hk, _⟩ := h
      rw[has_nil] at hk
      contradiction
    | cons k ks ih =>
    -- ih : (∃ k', Has k' ks ^ pre n k') -> Has p (table n ks)
    intro h
    obtain ⟨k', hk', hp⟩ := h
    -- hp : pre n k' = p
    rw[has_cons] at hk'
    -- k' = k ∨ Has k' ks
    rw [table_cons, has_cons]
    -- goal: p = pre n k ∨ Has p (table n ks)
    obtain e | r := hk'
    -- since hk' is a disjunction then you need to prove the goal fro BOTH of the cases
    · left
      rw [← hp, e]
    · right
      exact ih ⟨k', r, hp⟩

-- Lookup of p on level n succeeds iff p is the length-n prefix of a key in S
-- Here is where we finally get to use the two lengthy theorems we proved above!
theorem lookup_correct (n : Nat) (p : List Bool) (S : List (List Bool)) :
    Has p (table n S) ↔ ∃ (k : List Bool), Has k S ∧ pre n k = p := by
    constructor
    · exact table_sound n p S
    · exact table_complete n p S

/-! ## prefix_mono : stored prefixes are closed under shortening -/
-- This is essentially needed for binary searching over the levels

-- If x's length-n prefix is stored on level n, then x's length-j prefix is
-- stored on level j, for every j ≤ n.
theorem prefix_mono (S : List (List (Bool))) (x : List Bool) (j n : Nat) :
    j ≤ n -> Has (pre n x) (table n S) -> Has (pre j x) (table j S) := by
    intro hjn h
    obtain ⟨k, hk, hp⟩ := table_sound n (pre n x) S h
    -- hp : pre n k = pre n x
    apply table_complete j (pre j x) S
    refine ⟨k, hk, ?_⟩
    -- Below is where we use our lengthy pre_pre theorem proven previously
    have h1 : pre j (pre n k) = pre j k := pre_pre k j n hjn
    have h2 : pre j (pre n x) = pre j x := pre_pre x j n hjn

    rw [← h1, ← h2, hp]

/-! ## Space bound -/
-- *for a single level* we show that it has len S = |S|
theorem table_len (n : Nat) (S : List (List Bool)) : len (table n S) = len S := by
    induction S with
    | nil =>
      rw[table_nil]
    | cons k ks ih =>
    -- ih : len (table n ks) = len ks
    rw [table_cons, len_cons, len_cons, ih]

-- *All levels 0...w together* hold exactly (w+1) * |S| entries
-- Proves Space: O(n · log U)
theorem space_bound (S : List (List Bool)) :
    ∀ (w : Nat), total w S = (w + 1) * len S := by
    intro w
    induction w with
    | zero =>
      rw[total_zero, table_len]
      rw [Nat.one_mul]
    | succ m ih =>
    -- ih : total m s = (m + 1) * len S
    rw [total_succ, table_len, ih]
    -- Next step is "by math"
    rw [Nat.succ_mul (m + 1) (len S), Nat.add_comm]

/-! ## Insertion adds one prefix per level -/
theorem prefixes_insert (n : Nat) (k : List Bool) (S : List (List Bool)) :
    table n (insert k S) = pre n k :: table n S := by
    rw [insert_def, table_cons]

-- Adds one prefix to the the n-th level, ∀ n : Nat
theorem prefixes_insert_len (n : Nat) (k : List Bool) (S : List (List Bool)) :
    len (table n (insert k S)) = len (table n S) + 1 := by
  rw[prefixes_insert, len_cons, Nat.add_comm]

/-! # Part 2: Binary search over levels
## The Goal
Given a query key x, we want the LCA level: the DEEPEST level L (0 ≤ L ≤ w)
whose hash table contains x's length-L prefix. This is how an x-fast trie finds
the longest prefix of x that exists in the trie.

Scanning levels 0, 1, 2, ... would cost w lookups. Binary search over the levels
costs about log w lookups, because of prefix_mono (Part 1): if level n holds
x's prefix, so does every shallower level. So the levels look like

    level:    0  1  2  ...  L  | L+1 ... w
    stored?   ✓  ✓  ✓   ...  ✓ |  ✗  ...  ✗

and binary search finds the ✓/✗ boundary.


## Outline
2.1. Binary search on ANY predicate st and proves: if st lo holds and st hi fails, the search returns a boundary L with st L and ¬ st (L+1).

2.2. Plug in st := "level n stores x's prefix" and check the hypotheses of 2.1.
Proves: level 0 is stored, level w+1 is not, and stored levels are closed under shortening (this is prefix_mono from Part 1).

2.3. Why the boundary is the DEEPEST stored level. Proves: for a downward-closed st, no level deeper than the boundary is stored.

2.4. The final theorem binSearch_correct, which combines 2.1 - 2.3.

Not proven but easy to deduce: the lookup CONUT.
The fuel f is an upper bound on the number of probes, and the hypothesis
w < 2^f says f ≈ log w suffices; the cost bound is
read off from the definition of bs --> f = O(log w) = O(log log U)
-/

/-! ## 2.1 Binary search on an arbitrary predicate -/

-- bs st f lo hi : assumes st lo, ¬ st hi (answer is between two known endpoints). Probe the middle level, keep one half.
-- f = fuel = maximum number of probes (hash lookups).
open Classical in
noncomputable def bs (st : Nat -> Prop) (f lo hi : Nat) : Nat :=
  match f with
  | 0 => lo
  | f' + 1 =>
    if hi ≤ lo + 1 then lo
    else if st ((lo + hi) / 2) then bs st f' ((lo + hi) / 2) hi
    else bs st f' lo ((lo + hi) / 2)

/- ### Unfolding lemmas: one per branch of bs (like the characteristic lemmas in Part 1) -/

theorem bs_zero (st : Nat -> Prop) (lo hi : Nat) : bs st 0 lo hi = lo := by
  rw[bs]

-- window has width 1: the boundary is lo
theorem bs_done (st : Nat -> Prop) (f lo hi : Nat) (hd : hi ≤ lo + 1) :
    bs st (f + 1) lo hi = lo := by
    rw[bs, ite_eq_left hd]

-- middle level is stored: boundary is in the right half [mid, hi]
theorem bs_right (st : Nat -> Prop) (f lo hi : Nat)
    (hd : ¬ hi ≤ lo + 1) (hs : st ((lo + hi) / 2)) :
     bs st (f + 1) lo hi = bs st f ((lo + hi) / 2) hi := by
     rw [bs, ite_eq_right hd, ite_eq_left hs]

-- middle level is not stored: boundary is in the left half [lo, mid]
theorem bs_left (st : Nat -> Prop) (f lo hi : Nat)
    (hd : ¬ hi ≤ lo + 1) (hs : ¬ st ((lo + hi) / 2)) :
    bs st (f + 1) lo hi = bs st f lo ((lo + hi) / 2) := by
    rw[bs, ite_eq_right hd, ite_eq_right hs]

/- ### Correctness of the search

Invariant: st lo, ¬ st hi, lo < hi, and the window is small enough for the fuel
(hi - lo ≤ 2^f). Each probe halves the window and uses one unit of fuel, and the
invariant is preserved. When the window has width 1 (hi = lo + 1) we are done.

-/

-- Result L has st L and ¬ st (L+1).
theorem bs_correct (st : Nat -> Prop) :
    ∀ (f lo hi : Nat), st lo -> ¬ st hi -> lo < hi -> hi - lo ≤ 2 ^ f ->
    st (bs st f lo hi) ∧ ¬ st ((bs st f lo hi) + 1) := by
    intro f
    induction f with
    | zero =>
      -- fuel 0 forces window width 1 (since hi - lo ≤ 2^0 = 1)
      intro lo hi h1 h2 h3 h4
      have e : lo + 1 = hi := by
        rw [Nat.pow_zero] at h4
        omega
      rw[bs, e]
      exact  ⟨h1, h2⟩
    | succ f ih =>
    -- ih : the claim for fuel f, any window
    intro lo hi h1 h2 h3 h4
    -- the window fits 2^f * 2 so each half fits 2^f
    have h5 : hi - lo ≤ 2 ^ f * 2 := by
      rw [← Nat.pow_succ]
      exact h4
    by_cases hd : hi ≤ lo + 1
    -- pos case where hd : hi ≤ lo + 1
    -- window already width 1: return lo
    · rw [bs_done st f lo hi hd]
      have e : lo +1 = hi := by omega
      rw[e]
      exact  ⟨h1, h2⟩
    -- neg case where hd : ¬hi ≤ lo + 1
    · by_cases hs : st ((lo + hi) / 2)
       -- recurse on the right half [mid, hi]
      · rw[bs_right st f lo hi hd hs]
        exact ih ((lo + hi) / 2) hi hs h2 (by omega) (by omega)
      -- recurse on the left half [lo, mid]
      · rw [bs_left st f lo hi hd hs]
        exact ih lo ((lo + hi) / 2) h1 hs (by omega) (by omega)

/-! ## 2.2 The predicate for tries: "level n stores x's prefix" -/
-- stored S x w n : level n's hash table contains x's length-n prefix (levels are 0..w)
-- st n :=  "level n's table has x's length-n prefix".
abbrev stored (S : List (List Bool)) (x : List Bool) (w n : Nat) : Prop :=
  n ≤ w ∧ Has (pre n x) (table n S)

-- Left end of the window: level 0 is stored (the root, as long as S is nonempty).
theorem stored_zero (S : List (List Bool)) (x : List Bool) (w : Nat)
    (hne : ∃ (k : List Bool), Has k S) : stored S x w 0 := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨Nat.zero_le w, table_complete 0 (pre 0 x) S ⟨k, hk, rfl⟩⟩

-- Right end of the window: level w+1 does not exist, so it is not stored
theorem stored_top (S : List (List Bool)) (x : List Bool) (w : Nat) :
    ¬ stored S x w (w + 1) :=
  fun h => Nat.not_succ_le_self w h.1

-- Stored levels are closed under shortening (prefix_mono from Part 1, lifted to `stored`).
theorem stored_mono (S : List (List Bool)) (x : List Bool) (w : Nat) :
    ∀ (m n : Nat), m ≤ n -> stored S x w n -> stored S x w m := by
    intro m n hmn h
    obtain ⟨hn1, hn2⟩ := h
    exact ⟨Nat.le_trans hmn hn1, prefix_mono S x m n hmn hn2⟩

/-! ## 2.3 A boundary of a downward-closed predicate is the deepest level
Shows that once you have found the boundary the subsequent levels are ✗-/
-- If st is closed under shortening and ¬ st (L+1), then nothing deeper than L satisfies st.
theorem boundary_is_deepest (st : Nat -> Prop)
    (hmono : ∀ (m n : Nat), m ≤ n -> st n -> st m)
    (L n : Nat) (hL : ¬ st (L + 1)) (hn : st n) : n ≤ L := by
    by_cases h : n ≤ L
    · exact h
    -- Proof by contradiction.
    · exact absurd (hmono (L + 1) n (by omega) hn) hL


/-! ## 2.4 The binary search finds the LCA level -/
-- The level returned by the search: start with the window [0, w+1] and fuel f.
noncomputable abbrev lcaLevel (S : List (List Bool)) (x : List Bool) (w f : Nat) : Nat :=
  bs (stored S x w) f 0 (w + 1)

-- Apply bs_correct (2.1) with the window ends from 2.2.
theorem lca_boundary (S : List (List Bool)) (x : List Bool) (w f : Nat)
    (hne : ∃ (k : List Bool), Has k S) (hf : w < 2 ^ f) :
    stored S x w (lcaLevel S x w f) ∧ ¬ stored S x w (lcaLevel S x w f + 1) :=
    bs_correct (stored S x w) f 0 (w + 1)
    (stored_zero S x w hne) (stored_top S x w) (Nat.zero_lt_succ w) (by omega)

-- Apply boundary_is_deepest (2.3) with stored_mono (2.2).
-- i.e. no subsequent level from L+1 (or the boundary) onwards has a prefix of x
-- s.t. L is the lowest common ancesor
theorem lca_deepest (S : List (List Bool)) (x : List Bool) (w f : Nat)
    (hne : ∃ (k : List Bool), Has k S) (hf : w < 2 ^ f) :
    ∀ (n : Nat), stored S x w n -> n ≤ lcaLevel S x w f :=
    fun n hn =>
      boundary_is_deepest (stored S x w) (stored_mono S x w)
      (lcaLevel S x w f) n (lca_boundary S x w f hne hf).2 hn


-- Final Result on the real tables (w < 2^f): the search returns the DEEPEST level L whose table
-- has x's prefix: L is stored, L+1 is not, AND no deeper level is stored.
theorem binSearch_correct (S : List (List Bool)) (x : List Bool) (w f : Nat)
    (hne : ∃ (k : List Bool), Has k S) (hf : w < 2 ^ f) :
    stored S x w (lcaLevel S x w f) ∧
    ¬ stored S x w (lcaLevel S x w f + 1) ∧
    ∀ (n : Nat), stored S x w n -> n ≤ lcaLevel S x w f :=
  ⟨(lca_boundary S x w f hne hf).1,
   (lca_boundary S x w f hne hf).2,
   lca_deepest S x w f hne hf⟩
