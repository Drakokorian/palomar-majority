module

public import Std

@[expose] public section

namespace Majority
abbrev C := Fin 4

-- An edge list without repetitions, in increasing endpoint order.
abbrev Edge (n : Nat) := Fin n × Fin n
/-- A triangle with a single pendant edge at vertex zero. -/
def paw : List (Edge 4) := [(0,1),(0,2),(0,3),(1,2)]
def incident {n} (v : Fin n) (e : Edge n) : Bool := e.1 == v || e.2 == v
def degree {n} (E : List (Edge n)) (v : Fin n) := (E.filter (incident v)).length
def adj {n} (e f : Edge n) : Bool :=
  e != f && (incident e.1 f || incident e.2 f)
def admissible {n} (E : List (Edge n)) : Prop :=
  (∀ f ∈ E, (E.filter (fun g => g == f)).length = 1) ∧ ∀ e ∈ E, e.1 < e.2 ∧ degree E e.1 + degree E e.2 ≠ 3
def strong {n} (E : List (Edge n)) (c : Edge n → C) : Prop :=
  ∀ e ∈ E, ∀ i : C,
    2 * ((E.filter (adj e)).filter (fun f => c f == i)).length ≤ (E.filter (adj e)).length
def Conjecture14 : Prop :=
  ∀ n : Nat, ∀ E : List (Edge n), admissible E → ∃ c, strong E c

theorem transfer (du dv ku kv a b : Nat)
    (hu : 3 + 2 * ku ≤ du) (hv : 3 + 2 * kv ≤ dv)
    (h : 2 * a ≤ 4) (g : b ≤ a + ku + kv) :
    2 * b + 2 ≤ du + dv := by omega

def fits (t m x y : C) : Bool := x != t && (y == t || y == m || x == m)
def feasible (t m u n v p : C) : Bool :=
  [0,1,2,3].any fun y : C =>
  [0,1,2,3].any fun x : C =>
  [0,1,2,3].any fun z : C =>
  let w : C := ⟨(6 - (x.val + y.val + z.val)) % 4, by omega⟩
  x != y && x != z && x != w && y != z && y != w && z != w &&
    fits t m x y && fits u n z y && fits v p w y

set_option maxHeartbeats 1500000 in
theorem star : ∀ t m u n v p : C, t ≠ m → u ≠ n → v ≠ p →
    feasible t m u n v p = true := by decide
end Majority
namespace Majority
theorem transferGeneral (du dv su sv ku kv a b : Nat)
    (hu : su + 2 * ku ≤ du) (hv : sv + 2 * kv ≤ dv)
    (h : 2 * a + 2 ≤ su + sv) (g : b ≤ a + ku + kv) :
    2 * b + 2 ≤ du + dv := by omega
theorem blocks (d : Nat) (hd : 5 ≤ d) :
    ∃ r s : Nat, 3 * r + 2 * s = d ∧ 1 ≤ r ∧ s ≤ 2 ∧
      3 + 2 * (r + s - 1) ≤ d := by
  refine ⟨(d - 4) / 3 + (if d % 3 = 0 then 2 else if d % 3 = 2 then 1 else 0),
    (3 - d % 3) % 3, ?_⟩
  split <;> try split
  all_goals omega
end Majority

namespace Majority
def count (L : List C) (i : C) := (L.filter (fun j => j == i)).length
def safe (L : List C) : Prop := ∀ i, 2 * count L i ≤ L.length
def light (L : List C) : Prop := ∀ i, count L i ≤ 1

theorem count_append (L R : List C) (i : C) :
    count (L ++ R) i = count L i + count R i := by
  simp [count,List.filter_append]

-- Removing a padding colour cannot increase any multiplicity.
theorem dropPad (A B : List C) (a : C) (h : light (A ++ [a] ++ B)) :
    light (A ++ B) := by
  intro i
  specialize h i
  simp only [count_append] at *
  omega

-- One extra block away from the tested edge, with the half-degree budget tracked.
def blocksOK (bs : List (List C)) : Prop := ∀ L ∈ bs, light L
def added (bs : List (List C)) (i : C) : Nat :=
  (bs.map (fun L => count L i)).foldr Nat.add 0

theorem charge (bs : List (List C)) (h : blocksOK bs) (i : C) :
    added bs i ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    have u := h a (by simp) i
    have v := ih (fun L hl => h L (by simp [hl]))
    change count a i + added t i ≤ t.length + 1
    omega

-- This condition on actual lists of open-neighbourhood colours suffices even
-- when the presentation orders of the old and new neighbourhoods differ.
structure Lift (L : List C) where
  core : List C
  extra : List (List C)
  ok : safe core
  proper : blocksOK extra
  budget : core.length + 2 * extra.length ≤ L.length
  cover : ∀ i, count L i ≤ count core i + added extra i

theorem safeLift {L : List C} (w : Lift L) : safe L := by
  intro i
  have a := w.ok i
  have b := charge _ w.proper i
  have c := w.budget
  have d := w.cover i
  omega

def colours {n} (E : List (Edge n)) (c : Edge n → C) (e : Edge n) :=
  (E.filter (adj e)).map c

theorem mapCount {n} (E : List (Edge n)) (c : Edge n → C) (i : C) :
    count (E.map c) i = (E.filter (fun f => c f == i)).length := by
  induction E with
  | nil => rfl
  | cons a t ih =>
    unfold count at *
    simp only [List.map_cons,List.filter_cons]
    split <;> simp [ih]

theorem strong_of_lifts {n} (E : List (Edge n)) (c : Edge n → C)
    (w : ∀ e ∈ E, Lift (colours E c e)) : strong E c := by
  intro e he i
  have h := safeLift (w e he) i
  unfold colours at h
  rw [mapCount,List.length_map] at h
  exact h

theorem mixed (L R : List C) (l : L.length = 3) (r : R.length = 2)
    (p : light R) (cap : ∀ i, count L i ≤ 2)
    (avoid : ∀ i, count L i = 2 → count R i = 0) : safe (L ++ R) := by
  intro i
  rw [count_append,List.length_append,l,r]
  specialize p i
  specialize cap i
  specialize avoid i
  omega

theorem quartic (L R : List C) (l : L.length = 3) (r : R.length = 3)
    (p : ∀ i, count R i ≤ 2) (cap : ∀ i, count L i ≤ 2)
    (avoid : ∀ i, count L i = 2 → count R i ≠ 2) : safe (L ++ R) := by
  intro i
  rw [count_append,List.length_append,l,r]
  specialize p i
  specialize cap i
  specialize avoid i
  omega

-- Reinstating a detached incidence at a formerly cubic endpoint.
theorem restore (L R : List C) (l : L.length = 3) (r : R.length = 2)
    (p : light R) (cap : ∀ i, count L i ≤ 2)
    (avoid : ∀ i, count L i = 2 → count R i = 0) (b : C) :
    safe (L ++ b :: R) := by
  apply quartic _ _ l (by simp [r]) _ cap
  · intro i hi
    have a := avoid i hi
    unfold count at *
    rw [List.filter_cons]
    split <;> simp [a]
  · intro i
    have a := p i
    unfold count at *
    rw [List.filter_cons]
    split <;> simp <;> omega

def test (L : List C) : Bool :=
  [0,1,2,3].all fun i : C => decide (2 * count L i ≤ L.length)

theorem test_spec (L : List C) (h : test L = true) : safe L := by
  intro i
  have mem : ∀ j : C, j ∈ ([0,1,2,3] : List C) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h i (mem i))

-- Group II. The three lists are respectively the direct edge's
-- neighbourhood and the two terminal neighbourhoods of the second mark.
set_option synthInstance.maxHeartbeats 100000 in
theorem asymmetric : ∀ e f g d : C, (e != f && e != g && e != d &&
    f != g && f != d && g != d) = true →
    (test [e,e,f,f,g] && test [d,e,f,f] && test [d,g,e] &&
     test [g,e,f,f,e] && test [d,e,f,f] && test [d,e,g]) = true := by decide

def K : List (Edge 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)]
def kc (e : Edge 5) : C := if e.2.val < 3 then 0 else
    ⟨(e.1.val + 1) % 4, by omega⟩
theorem exception : strong K kc := by
  have h : K.all (fun e => test (colours K kc e)) = true := by decide
  intro e he i
  have a := test_spec _ (List.all_eq_true.mp h e he) i
  unfold colours at a
  rw [mapCount,List.length_map] at a
  exact a

end Majority
namespace Majority

theorem star_witness (t m u n v p : C) (ht : t ≠ m) (hu : u ≠ n) (hv : v ≠ p) :
    ∃ x z w y : C, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      fits t m x y = true ∧ fits u n z y = true ∧ fits v p w y = true := by
  have h := star t m u n v p ht hu hv
  unfold feasible at h
  obtain ⟨y,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨x,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨z,_,h⟩ := List.any_eq_true.mp h
  refine ⟨x,z,⟨(6 - (x.val + y.val + z.val)) % 4, by omega⟩,y,?_⟩
  simpa only [Bool.and_eq_true,bne_iff_ne,and_assoc] using h

-- Literal test on both sides of the special three-edge thread.
theorem thread : ∀ t m u n : C,
    fits t m u n = true ↔ (t ≠ u ∧
      ∃ a : C, (a = t ∨ a = m) ∧ (a = u ∨ a = n)) := by
  intro t m u n
  simp only [fits,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨hne,(h|h)|h⟩
    · exact ⟨Ne.symm hne,t,Or.inl rfl,Or.inr h.symm⟩
    · exact ⟨Ne.symm hne,m,Or.inr rfl,Or.inr h.symm⟩
    · exact ⟨Ne.symm hne,u,Or.inr h,Or.inl rfl⟩
  · rintro ⟨hne,a,ha,hb⟩
    refine ⟨Ne.symm hne,?_⟩
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (hne rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr rfl)

def allDiff (a b c d : C) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d

-- Two parallel pairs in group I, repeated colour a on the direct edges.
-- g and h may already have been interchanged with the respective missing colours.
theorem two_pairs : ∀ a b d r : C, allDiff a b d r = true →
    (([r,d] : List C).all fun g =>
      ([r,b] : List C).all fun h =>
        test [a,b,d,b,g] && test [a,b,d,d,h] &&
        test [a,a,d,b] && test [a,g,b] &&
        test [a,a,b,d] && test [a,h,d]) = true := by decide

-- The two forced ends of a path. Recolour the first edge if the
-- neighbouring outward choices coincide. The left group then becomes proper.
theorem repair (r s f g : C) (hr : r ≠ f) (hs : s ≠ f)
    (hg : g ≠ r) : ∃ t : C, t ≠ r ∧ t ≠ s ∧ (r ≠ s ∨ t = g) := by
  by_cases h : r = s
  · subst s
    exact ⟨g,hg,hg,Or.inr rfl⟩
  · exact ⟨f,Ne.symm hr,Ne.symm hs,Or.inl h⟩

-- A closed formal reduction to the construction of explicit lifts on the graph.
def Construction : Prop :=
  ∀ n : Nat, ∀ E : List (Edge n), admissible E →
    ∃ c : Edge n → C, ∀ e ∈ E, Nonempty (Lift (colours E c e))

theorem reduction (build : Construction) : Conjecture14 := by
  intro n E h
  obtain ⟨c,w⟩ := build n E h
  exact ⟨c,strong_of_lifts E c (fun e he => Classical.choice (w e he))⟩

end Majority



namespace Majority.Split
variable {α : Type} {n : Nat}

/-- A block represents one vertex. A padded block carries one extra private leaf.
Only the original edge labels are stored. -/
structure Cell (α : Type) where
  edges : List α
  pad : Bool
  deriving DecidableEq

def Cell.d (b : Cell α) := b.edges.length + (if b.pad then 1 else 0)
def Cell.valid (b : Cell α) :=
  b.d ≤ 4 ∧ (b.pad = true → b.edges.length = 2)

def flatten : List (Cell α) → List α
  | [] => []
  | b :: bs => b.edges ++ flatten bs

def hits (c : α → C) (L : List α) (i : C) := count (L.map c) i

theorem hits_append (c : α → C) (L M : List α) (i : C) :
    hits c (L ++ M) i = hits c L i + hits c M i := by
  simp [hits,List.map_append,count_append]

/-- Every part is a triple or padded pair. At least one part is a triple. -/
inductive Large : List α → List (Cell α) → Prop where
  | triple (a b c : α) : Large [a,b,c] [⟨[a,b,c],false⟩]
  | pair (a b : α) {L B} : Large L B → Large (a::b::L) (⟨[a,b],true⟩::B)
  | three (a b c : α) {L B} : Large L B → Large (a::b::c::L) (⟨[a,b,c],false⟩::B)

theorem large_exists (L : List α) (h : L.length = 3 ∨ 5 ≤ L.length) :
    ∃ B, Large L B := by
  match L with
  | [] | [_] | [_,_] | [_,_,_,_] => simp at h
  | [a,b,c] => exact ⟨_, .triple a b c⟩
  | [a,b,c,d,e] => exact ⟨_, .pair a b (.triple c d e)⟩
  | [a,b,c,d,e,f] => exact ⟨_, .three a b c (.triple d e f)⟩
  | a::b::c::d::e::f::g::t =>
    obtain ⟨B,hB⟩ := large_exists (c::d::e::f::g::t) (Or.inr (by simp))
    exact ⟨_, .pair a b hB⟩
termination_by L.length

theorem large_flat {L : List α} {B} (h : Large L B) : flatten B = L := by
  induction h <;> simp_all [flatten]

theorem large_cells {L : List α} {B} (h : Large L B) :
    ∀ b ∈ B, b.valid ∧ b.d = 3 := by
  induction h <;> simp_all [Cell.valid, Cell.d]

theorem large_length {L : List α} {B} (h : Large L B) :
    L.length ≥ 2 * B.length + 1 := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem large_hits {L : List α} {B} (h : Large L B) (c : α → C) (i : C)
    (p : ∀ b ∈ B, hits c b.edges i ≤ 1) :
    hits c L i ≤ B.length ∧
    ∀ b ∈ B, hits c L i + 1 ≤ hits c b.edges i + B.length := by
  induction h with
  | triple a b d =>
    have u := p _ (List.mem_cons.mpr (Or.inl rfl))
    exact ⟨u,by simp⟩
  | @pair a b L B _ ih =>
    have u : hits c [a,b] i ≤ 1 := p _ (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨w,z⟩ := ih (fun q hq => p q (List.mem_cons.mpr (Or.inr hq)))
    rw [show a::b::L = [a,b] ++ L from rfl, hits_append,List.length_cons]
    refine ⟨by omega,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | m
    · simp only; omega
    · specialize z q m
      omega
  | @three a b d L B _ ih =>
    have u : hits c [a,b,d] i ≤ 1 := p _ (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨w,z⟩ := ih (fun q hq => p q (List.mem_cons.mpr (Or.inr hq)))
    rw [show a::b::d::L = [a,b,d] ++ L from rfl, hits_append,List.length_cons]
    refine ⟨by omega,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | m
    · simp only; omega
    · specialize z q m
      omega

def starAt (E : List (Edge n)) (v : Fin n) := E.filter (incident v)

theorem no_overlap (e f : Edge n) (he : e.1 < e.2) (hf : f.1 < f.2)
    (a : incident e.1 f = true) (b : incident e.2 f = true) : f = e := by
  simp [incident] at a b
  apply Prod.ext <;> omega

def bit (p : Bool) : Nat := if p then 1 else 0
def tally (E : List α) (p : α → Bool) := (E.filter p).length

theorem tally_cons (E : List α) (p : α → Bool) (x : α) :
    tally (x::E) p = bit (p x) + tally E p := by
  unfold bit tally
  rw [List.filter_cons]
  split <;> simp [Nat.add_comm]

theorem tally_double (E : List α) (q p : α → Bool) :
    tally (E.filter q) p = tally E (fun x => q x && p x) := by
  simp [tally,List.filter_filter,Bool.and_comm]

theorem entry (e x : Edge n) (he : e.1 < e.2) (hx : x.1 < x.2)
    (p : Edge n → Bool) :
    bit (incident e.1 x && p x) + bit (incident e.2 x && p x) =
    bit (adj e x && p x) + 2 * bit (p e) * bit (x == e) := by
  by_cases h : x = e
  · subst x
    cases t : p e <;> simp [adj,incident,bit,t]
  · have g := no_overlap e x he hx
    unfold adj
    cases a : incident e.1 x <;> cases b : incident e.2 x
    · simp [bit,h]
    · simp [bit,h,Ne.symm h]
    · simp [bit,h,Ne.symm h]
    · exact False.elim (h (g a b))

theorem double_count (E : List (Edge n)) (e : Edge n) (he : e.1 < e.2)
    (sorted : ∀ f ∈ E, f.1 < f.2) (p : Edge n → Bool) :
    tally (starAt E e.1) p + tally (starAt E e.2) p =
    tally (E.filter (adj e)) p + 2 * bit (p e) * tally E (fun f => f == e) := by
  unfold starAt
  rw [tally_double,tally_double,tally_double]
  induction E with
  | nil => simp [tally]
  | cons x E ih =>
    have u := entry e x he (sorted x (by simp)) p
    specialize ih (fun f h => sorted f (by simp [h]))
    simp only [tally_cons,Nat.mul_add]
    omega

theorem neighbourhood (E : List (Edge n)) (h : admissible E) (e : Edge n) (he : e ∈ E)
    (p : Edge n → Bool) :
    tally (starAt E e.1) p + tally (starAt E e.2) p =
    tally (E.filter (adj e)) p + 2 * bit (p e) := by
  have t := double_count E e (h.2 e he).1 (fun f hf => (h.2 f hf).1) p
  have s : tally E (fun f => f == e) = 1 := h.1 e he
  rwa [s,Nat.mul_one] at t

theorem sizes (E : List (Edge n)) (h : admissible E) (e : Edge n) (he : e ∈ E) :
    (starAt E e.1).length + (starAt E e.2).length = (E.filter (adj e)).length + 2 := by
  have t := neighbourhood E h e he (fun _ => true)
  have alltrue : ∀ L : List (Edge n), L.filter (fun _ => true) = L := fun _ => List.filter_eq_self.mpr (by simp)
  simpa [tally,bit,alltrue] using t

theorem amounts (E : List (Edge n)) (h : admissible E) (e : Edge n) (he : e ∈ E)
    (c : Edge n → C) (i : C) :
    hits c (starAt E e.1) i + hits c (starAt E e.2) i =
    ((E.filter (adj e)).filter (fun f => c f == i)).length + 2 * bit (c e == i) := by
  unfold hits
  rw [mapCount,mapCount]
  exact neighbourhood E h e he (fun f => c f == i)

inductive Plan : List α → List (Cell α) → Prop where
  | keep (L : List α) (h : L.length ≤ 4) : Plan L [⟨L,false⟩]
  | split {L B} (h : 5 ≤ L.length) (s : Large L B) : Plan L B

theorem plan_exists (L : List α) : ∃ B, Plan L B := by
  by_cases h : L.length ≤ 4
  · exact ⟨_,.keep L h⟩
  · obtain ⟨B,hB⟩ := large_exists L (Or.inr (by omega))
    exact ⟨B,.split (by omega) hB⟩

theorem plan_flat {L : List α} {B} (p : Plan L B) : flatten B = L := by
  cases p with
  | keep => simp [flatten]
  | split _ t => exact large_flat t

theorem plan_cell {L : List α} {B} (p : Plan L B) (b : Cell α) (hb : b ∈ B) :
    b.valid ∧ (b.d = L.length ∨ b.d = 3) := by
  cases p with
  | keep h =>
    simp at hb
    subst b
    simp [Cell.valid,Cell.d,h]
  | split _ t =>
    have u := large_cells t b hb
    exact ⟨u.1,Or.inr u.2⟩

theorem contains {L : List α} {B} (p : Plan L B) (e : α) (he : e ∈ L) :
    ∃ b ∈ B, e ∈ b.edges := by
  rw [← plan_flat p] at he
  clear p
  induction B with
  | nil => simp [flatten] at he
  | cons a t ih =>
    rcases List.mem_append.mp he with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨b,hb,hm⟩ := ih h
      exact ⟨b,by simp [hb],hm⟩

def cubicOK (c : α → C) (B : List (Cell α)) :=
  ∀ b ∈ B, b.d = 3 → ∀ i, hits c b.edges i ≤ 1

/-- The extra charge at a merged endpoint is bounded by the degree increase.
The selected cell's virtual leaf contributes to its degree but never to its hits. -/
theorem merge {L : List α} {B} (p : Plan L B) (c : α → C) (h : cubicOK c B)
    (b : Cell α) (hb : b ∈ B) (i : C) :
    2 * hits c L i + b.d ≤ 2 * hits c b.edges i + L.length := by
  cases p with
  | keep =>
    simp at hb
    subst b
    simp [Cell.d]
  | split _ t =>
    have u := large_length t
    have v := (large_hits t c i (fun q hq => h q hq (large_cells t q hq).2 i)).2 b hb
    have w := (large_cells t b hb).2
    omega

abbrev Cells (n : Nat) := Fin n → List (Cell (Edge n))

def Prepared (E : List (Edge n)) (B : Cells n) : Prop :=
  (∀ v, flatten (B v) = starAt E v) ∧
  (∀ v, ∀ b ∈ B v, b.valid) ∧
  ∀ e ∈ E, ∀ a ∈ B e.1, e ∈ a.edges → ∀ b ∈ B e.2, e ∈ b.edges → a.d + b.d ≠ 3

def Coloured (E : List (Edge n)) (B : Cells n) (c : Edge n → C) : Prop :=
  (∀ v, cubicOK c (B v)) ∧
  ∀ e ∈ E, ∀ a ∈ B e.1, e ∈ a.edges → ∀ b ∈ B e.2, e ∈ b.edges →
    ∀ i, 2 * (hits c a.edges i + hits c b.edges i) + 2 ≤
      a.d + b.d + 4 * bit (c e == i)

def Quartic : Prop :=
  ∀ n : Nat, ∀ E : List (Edge n), admissible E →
    ∀ B : Cells n, Prepared E B → ∃ c, Coloured E B c

theorem prepare {E : List (Edge n)} (h : admissible E) {B : Cells n}
    (p : ∀ v, Plan (starAt E v) (B v)) : Prepared E B := by
  refine ⟨fun v => plan_flat (p v),fun v b hb => (plan_cell (p v) b hb).1,?_⟩
  intro e he a ha ea b hb eb
  have x := (plan_cell (p e.1) a ha).2
  have y := (plan_cell (p e.2) b hb).2
  have z : (starAt E e.1).length + (starAt E e.2).length ≠ 3 := (h.2 e he).2
  have da : 0 < a.d := by
    have := List.length_pos_of_mem ea
    unfold Cell.d
    omega
  have db : 0 < b.d := by
    have := List.length_pos_of_mem eb
    unfold Cell.d
    omega
  omega

theorem pullback {E : List (Edge n)} (h : admissible E) {B : Cells n}
    (p : ∀ v, Plan (starAt E v) (B v)) {c : Edge n → C} (w : Coloured E B c) :
    strong E c := by
  intro e he i
  obtain ⟨a,ha,ea⟩ := contains (p e.1) e (List.mem_filter.mpr ⟨he,by simp [incident]⟩)
  obtain ⟨b,hb,eb⟩ := contains (p e.2) e (List.mem_filter.mpr ⟨he,by simp [incident]⟩)
  have x := merge (p e.1) c (w.1 e.1) a ha i
  have y := merge (p e.2) c (w.1 e.2) b hb i
  have z := w.2 e he a ha ea b hb eb i
  have d := sizes E h e he
  have r := amounts E h e he c i
  omega

theorem of_quartic (core : Quartic) : Conjecture14 := by
  intro n E h
  let B : Cells n := fun v => Classical.choose (plan_exists (starAt E v))
  have p : ∀ v, Plan (starAt E v) (B v) :=
    fun v => Classical.choose_spec (plan_exists (starAt E v))
  obtain ⟨c,w⟩ := core n E h B (prepare h p)
  exact ⟨c,pullback h p w⟩

end Majority.Split



namespace Majority.Split
variable {α V : Type} {n : Nat}

/-- A finite collection of vertex names. Repeated names in the index list
are harmless. Incidences are read from the function, never from multiplicity
in that index. -/
structure Net (V α : Type) where
  vs : List V
  atV : V → Cell α

def joins (G : Net V α) (e : α) (v w : V) :=
  v ∈ G.vs ∧ w ∈ G.vs ∧ v ≠ w ∧ e ∈ (G.atV v).edges ∧ e ∈ (G.atV w).edges

structure Legal [BEq α] [LawfulBEq α] (G : Net V α) : Prop where
  bound : ∀ v ∈ G.vs, (G.atV v).valid
  once : ∀ v ∈ G.vs, ∀ e ∈ (G.atV v).edges,
    tally (G.atV v).edges (fun f => f == e) = 1
  other : ∀ v ∈ G.vs, ∀ e ∈ (G.atV v).edges, ∃ w, joins G e v w
  unique : ∀ e v w u, joins G e v w → joins G e v u → w = u
  simple : ∀ e f v w, joins G e v w → joins G f v w → e = f
  admiss : ∀ e v w, joins G e v w → (G.atV v).d + (G.atV w).d ≠ 3

def Good (G : Net V α) (c : α → C) :=
  (∀ v ∈ G.vs, (G.atV v).d = 3 → ∀ i, hits c (G.atV v).edges i ≤ 1) ∧
  ∀ e v w, joins G e v w → ∀ i,
    2 * (hits c (G.atV v).edges i + hits c (G.atV w).edges i) + 2 ≤
      (G.atV v).d + (G.atV w).d + 4 * bit (c e == i)

def NetGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α] (G : Net V α),
    Legal G → ∃ c, Good G c

theorem tally_pos [BEq α] [LawfulBEq α] {e : α} {L : List α} (h : e ∈ L) :
    0 < tally L (fun f => f == e) := by
  apply List.length_pos_of_mem (a := e)
  exact List.mem_filter.mpr ⟨h,by simp⟩

theorem tally_app (p : α → Bool) (L R : List α) :
    tally (L ++ R) p = tally L p + tally R p := by simp [tally,List.filter_append]

theorem inside {e : α} {B : List (Cell α)} :
    e ∈ flatten B ↔ ∃ b ∈ B, e ∈ b.edges := by
  induction B with
  | nil => simp [flatten]
  | cons a t ih => simp [flatten, List.mem_append,ih]

theorem unique_cell [BEq α] [LawfulBEq α] {e : α} {B : List (Cell α)}
    (h : tally (flatten B) (fun f => f == e) ≤ 1)
    (a : Cell α) (ha : a ∈ B) (ea : e ∈ a.edges) :
    tally a.edges (fun f => f == e) = 1 ∧ ∀ b ∈ B, e ∈ b.edges → b = a := by
  induction B with
  | nil => simp at ha
  | cons q t ih =>
    rw [flatten,tally_app] at h
    rcases List.mem_cons.mp ha with rfl|ma
    · have r := tally_pos ea
      refine ⟨by omega,?_⟩
      intro b hb eb
      rcases List.mem_cons.mp hb with rfl|mb
      · rfl
      · have u := tally_pos (inside.mpr ⟨b,mb,eb⟩)
        omega
    · obtain ⟨w,z⟩ := ih (by omega) ma
      refine ⟨w,?_⟩
      intro b hb eb
      rcases List.mem_cons.mp hb with rfl|mb
      · have u := tally_pos (inside.mpr ⟨a,ma,ea⟩)
        have v := tally_pos eb
        omega
      · exact z b mb eb

abbrev Site (n : Nat) := Fin n × Cell (Edge n)

def pack (E : List (Edge n)) (B : Cells n) : Net (Site n) (Edge n) where
  vs := E.flatMap fun e => [e.1,e.2].flatMap fun v => (B v).map fun b => (v,b)
  atV := Prod.snd

theorem packed {E : List (Edge n)} {B : Cells n} {v : Site n}
    (hv : v ∈ (pack E B).vs) : v.2 ∈ B v.1 := by
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp hv
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp m
  exact h

theorem registered {E : List (Edge n)} {B : Cells n} {e : Edge n} (he : e ∈ E)
    {v : Fin n} (hv : v = e.1 ∨ v = e.2) {b : Cell (Edge n)} (hb : b ∈ B v) :
    (v,b) ∈ (pack E B).vs := by
  exact List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨v,by simp [hv],
    List.mem_map.mpr ⟨b,hb,rfl⟩⟩⟩

theorem unpack {E : List (Edge n)} {B : Cells n} (p : Prepared E B) {v : Site n}
    (hv : v ∈ (pack E B).vs) {e : Edge n} (he : e ∈ v.2.edges) :
    e ∈ E ∧ (v.1 = e.1 ∨ v.1 = e.2) := by
  have t := inside.mpr ⟨v.2,packed hv,he⟩
  rw [p.1] at t
  obtain ⟨he,hv⟩ := List.mem_filter.mp t
  simp [incident] at hv
  exact ⟨he,hv.imp Eq.symm Eq.symm⟩

theorem cell_at {E : List (Edge n)} {B : Cells n} (h : admissible E)
    (p : Prepared E B) {v : Site n} (hv : v ∈ (pack E B).vs)
    {e : Edge n} (he : e ∈ v.2.edges) :
    tally v.2.edges (fun f => f == e) = 1 ∧
    ∀ b ∈ B v.1, e ∈ b.edges → b = v.2 := by
  have z := (unpack p hv he).1
  apply unique_cell _ _ (packed hv) he
  rw [p.1,starAt,tally_double]
  have r : tally E (fun f => f == e) = 1 := h.1 e z
  have u : incident v.1 e = true := by rcases (unpack p hv he).2 with a|a <;> simp [incident,a]
  have eq : (fun f => incident v.1 f && f == e) = (fun f => f == e) := by
    funext f
    by_cases q : f = e <;> simp [q,u]
  rw [eq,r]; exact Nat.le_refl 1

theorem different {E : List (Edge n)} {B : Cells n} (h : admissible E)
    (p : Prepared E B) {v w : Site n} {e : Edge n} (j : joins (pack E B) e v w) :
    v.1 ≠ w.1 := by
  obtain ⟨hv,hw,u,ev,ew⟩ := j
  intro r
  have t := (cell_at h p hv ev).2 w.2 (r.symm ▸ packed hw) ew
  exact u (Prod.ext r t.symm)

theorem endpoints {E : List (Edge n)} {B : Cells n} (h : admissible E)
    (p : Prepared E B) {v w : Site n} {e : Edge n} (j : joins (pack E B) e v w) :
    e ∈ E ∧ ((v.1 = e.1 ∧ w.1 = e.2) ∨ (v.1 = e.2 ∧ w.1 = e.1)) := by
  have d := different h p j
  obtain ⟨hv,hw,_,ev,ew⟩ := j
  obtain ⟨m,a⟩ := unpack p hv ev
  have b := (unpack p hw ew).2
  exact ⟨m,by omega⟩

theorem packedLegal {E : List (Edge n)} {B : Cells n} (h : admissible E)
    (p : Prepared E B) : Legal (pack E B) := by
  constructor
  · exact fun _ hv => p.2.1 _ _ (packed hv)
  · exact fun _ hv _ he => (cell_at h p hv he).1
  · intro v hv e he
    obtain ⟨m,a⟩ := unpack p hv he
    have d := (h.2 e m).1
    have make : ∀ t : Fin n, (t = e.1 ∨ t = e.2) → t ≠ v.1 →
        ∃ w, joins (pack E B) e v w := by
      intro t ht dt
      have u : e ∈ flatten (B t) := by
        rw [p.1]
        exact List.mem_filter.mpr ⟨m,by rcases ht with rfl|rfl <;> simp [incident]⟩
      obtain ⟨q,hq,eq⟩ := inside.mp u
      exact ⟨(t,q),hv,registered m ht hq,fun r => dt (congrArg Prod.fst r.symm),he,eq⟩
    rcases a with a|a
    · exact make e.2 (Or.inr rfl) (by omega)
    · exact make e.1 (Or.inl rfl) (by omega)
  · intro e v w u j k
    have a := (endpoints h p j).2
    have b := (endpoints h p k).2
    have d := different h p j
    have r : w.1 = u.1 := by omega
    apply Prod.ext r
    have m := packed j.2.1
    rw [r] at m
    exact (cell_at h p k.2.1 k.2.2.2.2).2 w.2 m j.2.2.2.2
  · intro e f v w j k
    obtain ⟨me,a⟩ := endpoints h p j
    obtain ⟨mf,b⟩ := endpoints h p k
    have de := (h.2 e me).1
    have df := (h.2 f mf).1
    apply Prod.ext <;> omega
  · intro e v w j
    obtain ⟨m,a⟩ := endpoints h p j
    have mv := packed j.1
    have mw := packed j.2.1
    rcases a with ⟨r,s⟩|⟨r,s⟩ <;> rw [r] at mv <;> rw [s] at mw
    · exact p.2.2 e m _ mv j.2.2.2.1 _ mw j.2.2.2.2
    · rw [Nat.add_comm]
      exact p.2.2 e m _ mw j.2.2.2.2 _ mv j.2.2.2.1

theorem of_net (core : NetGoal) : Conjecture14 := by
  apply of_quartic
  intro n E h B p
  obtain ⟨c,w⟩ := core _ _ _ (packedLegal h p)
  refine ⟨c,?_,?_⟩
  · intro v b hb hd i
    have pos : 0 < b.edges.length := by
      unfold Cell.d at hd
      split at hd <;> omega
    obtain ⟨e,he⟩ : ∃ e, e ∈ b.edges := by
      cases t : b.edges with
      | nil => simp [t] at pos
      | cons a l => exact ⟨a,by simp⟩
    have t := inside.mpr ⟨b,hb,he⟩
    rw [p.1] at t
    obtain ⟨m,r⟩ := List.mem_filter.mp t
    simp [incident] at r
    exact w.1 (v,b) (registered m (r.imp Eq.symm Eq.symm) hb) hd i
  · intro e he a ha ea b hb eb i
    have d := (h.2 e he).1
    have ne : (e.1,a) ≠ (e.2,b) := fun r => (show e.1 ≠ e.2 by omega) (congrArg Prod.fst r)
    exact w.2 e (e.1,a) (e.2,b)
      ⟨registered he (Or.inl rfl) ha,registered he (Or.inr rfl) hb,ne,ea,eb⟩ i

end Majority.Split


namespace Majority.Split
variable {α V : Type} {G : Net V α}
open Sum

def bonus (G : Net V α) (v : V) : List (α ⊕ V) :=
  if (G.atV v).pad then [inr v] else []

def padded (G : Net V α) : Net (V ⊕ V) (α ⊕ V) where
  vs := G.vs.map inl ++ G.vs.map inr
  atV
    | inl v => ⟨(G.atV v).edges.map inl ++ bonus G v,false⟩
    | inr v => ⟨bonus G v,false⟩

@[simp] theorem real_mem {v : V} : inl v ∈ (padded G).vs ↔ v ∈ G.vs := by
  simp [padded,List.mem_append,List.mem_map]
@[simp] theorem leaf_mem {v : V} : inr v ∈ (padded G).vs ↔ v ∈ G.vs := by
  simp [padded,List.mem_append,List.mem_map]
@[simp] theorem real_d (v : V) : ((padded G).atV (inl v)).d = (G.atV v).d := by
  simp [padded,Cell.d,bonus]; split <;> simp
@[simp] theorem leaf_d (v : V) :
    ((padded G).atV (inr v)).d = if (G.atV v).pad then 1 else 0 := by
  simp [padded,Cell.d,bonus]; split <;> simp

@[simp] theorem real_edge (e : α) (v : V) :
    inl e ∈ ((padded G).atV (inl v)).edges ↔ e ∈ (G.atV v).edges := by
  simp [padded,List.mem_append,List.mem_map,bonus]
@[simp] theorem no_real (e : α) (v : V) :
    inl e ∉ ((padded G).atV (inr v)).edges := by
  simp [padded,bonus]
@[simp] theorem new_real (u v : V) :
    inr u ∈ ((padded G).atV (inl v)).edges ↔ (G.atV v).pad = true ∧ u = v := by
  simp [padded,List.mem_append,List.mem_map,bonus]
@[simp] theorem new_leaf (u v : V) :
    inr u ∈ ((padded G).atV (inr v)).edges ↔ (G.atV v).pad = true ∧ u = v := by
  simp [padded,bonus]

theorem old_join (e : α) (u v : V ⊕ V) :
    joins (padded G) (inl e) u v ↔
      ∃ x y, u = inl x ∧ v = inl y ∧ joins G e x y := by
  cases u <;> cases v <;> simp [joins]
theorem new_join (t : V) (u v : V ⊕ V) :
    joins (padded G) (inr t) u v ↔ t ∈ G.vs ∧ (G.atV t).pad = true ∧
      ((u = inl t ∧ v = inr t) ∨ (u = inr t ∧ v = inl t)) := by
  cases u <;> cases v <;> simp [joins]
  all_goals
    first
    | exact fun _ _ ne _ a _ b => ne (a.symm.trans b)
    | constructor
      · rintro ⟨m,_,⟨p,rfl⟩,_,rfl⟩; exact ⟨m,p,rfl,rfl⟩
      · rintro ⟨m,p,rfl,rfl⟩; exact ⟨m,m,⟨p,rfl⟩,p,rfl⟩

variable [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]

local instance (priority := high) sumBEq {A B : Type} [DecidableEq A] [DecidableEq B] :
    BEq (A ⊕ B) := instBEqOfDecidableEq
local instance sumLaw {A B : Type} [DecidableEq A] [DecidableEq B] :
    LawfulBEq (A ⊕ B) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

theorem old_count (L : List α) (e : α) :
    tally (L.map (inl : α → α ⊕ V)) (fun f => f == inl e) = tally L (fun f => f == e) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,tally_cons,tally_cons,ih]
    have r : ((inl a : α ⊕ V) == inl e) = (a == e) := Bool.eq_iff_iff.mpr (by simp)
    rw [r]

theorem new_count (L : List α) (v : V) :
    tally (L.map (inl : α → α ⊕ V)) (fun f => f == inr v) = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,tally_cons,ih]
    simp [bit]

theorem pad_once (h : Legal G) (v : V ⊕ V) (hv : v ∈ (padded G).vs)
    (e : α ⊕ V) (he : e ∈ ((padded G).atV v).edges) :
    tally ((padded G).atV v).edges (fun f => f == e) = 1 := by
  cases v with
  | inl v =>
    cases e with
    | inl e =>
      rw [real_edge] at he
      change tally (_ ++ bonus G v) _ = _
      rw [tally_app,old_count,h.once v (real_mem.mp hv) e he]
      unfold bonus
      split <;> simp [tally]
    | inr t =>
      obtain ⟨a,rfl⟩ := (new_real _ _).mp he
      change tally (_ ++ bonus G t) _ = _
      rw [tally_app,new_count]
      simp [bonus,a,tally]
  | inr v =>
    cases e with
    | inl e => exact False.elim (no_real _ _ he)
    | inr t =>
      obtain ⟨a,rfl⟩ := (new_leaf _ _).mp he
      simp [padded,bonus,a,tally]

theorem pad_other (h : Legal G) (v : V ⊕ V) (hv : v ∈ (padded G).vs)
    (e : α ⊕ V) (he : e ∈ ((padded G).atV v).edges) :
    ∃ w, joins (padded G) e v w := by
  cases v with
  | inl v =>
    cases e with
    | inl e =>
      obtain ⟨w,j⟩ := h.other v (real_mem.mp hv) e ((real_edge _ _).mp he)
      exact ⟨inl w,(old_join _ _ _).mpr ⟨v,w,rfl,rfl,j⟩⟩
    | inr t =>
      obtain ⟨a,u⟩ := (new_real _ _).mp he
      subst t
      exact ⟨inr v,(new_join _ _ _).mpr ⟨real_mem.mp hv,a,Or.inl ⟨rfl,rfl⟩⟩⟩
  | inr v =>
    cases e with
    | inl e => exact False.elim (no_real _ _ he)
    | inr t =>
      obtain ⟨a,u⟩ := (new_leaf _ _).mp he
      subst t
      exact ⟨inl v,(new_join _ _ _).mpr ⟨leaf_mem.mp hv,a,Or.inr ⟨rfl,rfl⟩⟩⟩

theorem pad_unique (h : Legal G) (e : α ⊕ V) (v w u : V ⊕ V)
    (j : joins (padded G) e v w) (k : joins (padded G) e v u) : w = u := by
  cases e with
  | inl e =>
    obtain ⟨x,y,rfl,rfl,jj⟩ := (old_join _ _ _).mp j
    obtain ⟨a,b,t,rfl,kk⟩ := (old_join _ _ _).mp k
    cases t
    rw [h.unique _ _ _ _ jj kk]
  | inr t =>
    obtain ⟨_,_,a⟩ := (new_join _ _ _).mp j
    obtain ⟨_,_,b⟩ := (new_join _ _ _).mp k
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

theorem pad_simple (h : Legal G) (e f : α ⊕ V) (v w : V ⊕ V)
    (j : joins (padded G) e v w) (k : joins (padded G) f v w) : e = f := by
  cases e <;> cases f
  · obtain ⟨x,y,rfl,rfl,a⟩ := (old_join _ _ _).mp j
    obtain ⟨s,t,b,c,d⟩ := (old_join _ _ _).mp k
    cases b; cases c
    rw [h.simple _ _ _ _ a d]
  · obtain ⟨x,y,rfl,rfl,_⟩ := (old_join _ _ _).mp j
    simp [new_join] at k
  · obtain ⟨x,y,rfl,rfl,_⟩ := (old_join _ _ _).mp k
    simp [new_join] at j
  · obtain ⟨_,_,a⟩ := (new_join _ _ _).mp j
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [new_join] at k <;> simp_all

theorem pad_admiss (h : Legal G) (e : α ⊕ V) (v w : V ⊕ V)
    (j : joins (padded G) e v w) :
    ((padded G).atV v).d + ((padded G).atV w).d ≠ 3 := by
  cases e with
  | inl e =>
    obtain ⟨x,y,rfl,rfl,a⟩ := (old_join _ _ _).mp j
    simpa using h.admiss _ _ _ a
  | inr t =>
    obtain ⟨m,a,b⟩ := (new_join _ _ _).mp j
    have l := (h.bound t m).2 a
    have d : (G.atV t).d = 3 := by simp [Cell.d,a,l]
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [d,a]

theorem pad_legal (h : Legal G) : Legal (padded G) := by
  refine ⟨?_,pad_once h,pad_other h,pad_unique h,pad_simple h,pad_admiss h⟩
  intro v m
  cases v with
  | inl v => exact ⟨by rw [real_d]; exact (h.bound v (real_mem.mp m)).1, by simp [padded]⟩
  | inr v => exact ⟨by rw [leaf_d]; split <;> decide,by simp [padded]⟩

theorem pad_hits (c : α ⊕ V → C) (v : V) (i : C) :
    hits (fun e => c (inl e)) (G.atV v).edges i ≤
      hits c ((padded G).atV (inl v)).edges i := by
  change _ ≤ hits c ((G.atV v).edges.map inl ++ bonus G v) i
  rw [hits_append]
  unfold hits
  rw [List.map_map]
  exact Nat.le_add_right _ _

theorem unpad {c : α ⊕ V → C} (w : Good (padded G) c) :
    Good G (fun e => c (inl e)) := by
  constructor
  · intro v m d i
    exact Nat.le_trans (pad_hits c v i) (w.1 (inl v) (real_mem.mpr m) (by rwa [real_d]) i)
  · intro e v u j i
    have t := w.2 (inl e) (inl v) (inl u) ((old_join _ _ _).mpr ⟨v,u,rfl,rfl,j⟩) i
    rw [real_d,real_d] at t
    have a := pad_hits (G := G) c v i
    have b := pad_hits (G := G) c u i
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add a b)) 2) t

/-- Only graphs with actual, unpadded vertex stars remain. -/
def MaxFour : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (G : Net V α), Legal G → (∀ v, (G.atV v).pad = false) → ∃ c, Good G c

theorem of_maxFour (core : MaxFour) : Conjecture14 := by
  apply of_net
  intro V α _ _ _ _ G h
  obtain ⟨c,w⟩ := core _ _ _ (pad_legal h) (by intro v; cases v <;> rfl)
  exact ⟨_,unpad w⟩

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x : V} {e : α}

inductive Node (V : Type) where
  | old : V → Node V
  | hub
  | leaf : Bool → Node V
  deriving DecidableEq

inductive Tag (α : Type) where
  | orig : α → Tag α
  | extra : Bool → Tag α
  deriving DecidableEq

open Node Tag

def plain (G : Net V α) := ∀ v, (G.atV v).pad = false

structure Cut (G : Net V α) (x : V) (e : α) : Prop where
  real : x ∈ G.vs
  member : e ∈ (G.atV x).edges
  four : (G.atV x).d = 4
  parity : ∀ f y, joins G f x y → f ≠ e →
    (G.atV y).d = 2 ∨ (G.atV y).d = 4

def trim (G : Net V α) (x : V) (e : α) (v : V) :=
  if v = x then (G.atV v).edges.filter (fun f => f != e) else (G.atV v).edges

def cutNet (G : Net V α) (x : V) (e : α) : Net (Node V) (Tag α) where
  vs := hub :: leaf false :: leaf true :: G.vs.map old
  atV
    | old v => ⟨(trim G x e v).map orig,false⟩
    | hub => ⟨[orig e,extra false,extra true],false⟩
    | leaf b => ⟨[extra b],false⟩

def dest (x : V) (e f : α) (v : V) : Node V :=
  if v = x ∧ f = e then hub else old v
def back (x : V) : Node V → V
  | old v => v
  | _ => x

theorem back_dest (x v : V) (e f : α) :
    back x (dest x e f v) = v := by
  unfold dest
  split <;> simp_all [back]

@[simp] theorem old_vertex (v : V) :
    old v ∈ (cutNet G x e).vs ↔ v ∈ G.vs := by simp [cutNet,List.mem_map]
@[simp] theorem hub_vertex : hub ∈ (cutNet G x e).vs := by simp [cutNet]
@[simp] theorem leaf_vertex (b : Bool) : leaf b ∈ (cutNet G x e).vs := by
  cases b <;> simp [cutNet]
@[simp] theorem hub_d : ((cutNet G x e).atV hub).d = 3 := rfl
@[simp] theorem leaf_degree (b : Bool) : ((cutNet G x e).atV (leaf b)).d = 1 := rfl

theorem locate (k : Cut G x e) (f : α) (u : Node V) :
    (u ∈ (cutNet G x e).vs ∧ orig f ∈ ((cutNet G x e).atV u).edges) ↔
    (back x u ∈ G.vs ∧ f ∈ (G.atV (back x u)).edges ∧ dest x e f (back x u) = u) := by
  cases u with
  | hub =>
    simp [cutNet,back,dest,k.real]
    intro a; subst f; exact k.member
  | leaf b => simp [cutNet,back,dest]; split <;> simp
  | old v =>
    by_cases h : v = x
    · subst v
      by_cases a : f = e <;> simp [cutNet,back,dest,trim,List.mem_map,List.mem_filter,a]
    · simp [cutNet,back,dest,trim,List.mem_map,h]

theorem transport (k : Cut G x e) {f : α} {v w : V} (j : joins G f v w) :
    joins (cutNet G x e) (orig f) (dest x e f v) (dest x e f w) := by
  have a := (locate k f (dest x e f v)).mpr (by rw [back_dest]; exact ⟨j.1,j.2.2.2.1,rfl⟩)
  have b := (locate k f (dest x e f w)).mpr (by rw [back_dest]; exact ⟨j.2.1,j.2.2.2.2,rfl⟩)
  refine ⟨a.1,b.1,?_,a.2,b.2⟩
  intro r
  have t := congrArg (back x) r
  rw [back_dest,back_dest] at t
  exact j.2.2.1 t

theorem project (k : Cut G x e) {f : α} {v w : Node V}
    (j : joins (cutNet G x e) (orig f) v w) :
    joins G f (back x v) (back x w) ∧ dest x e f (back x v) = v ∧
      dest x e f (back x w) = w := by
  obtain ⟨a,b,c⟩ := (locate k f v).mp ⟨j.1,j.2.2.2.1⟩
  obtain ⟨d,r,s⟩ := (locate k f w).mp ⟨j.2.1,j.2.2.2.2⟩
  refine ⟨⟨a,d,?_,b,r⟩,c,s⟩
  intro z
  rw [z,s] at c
  exact j.2.2.1 c.symm

theorem extra_join (b : Bool) (u v : Node V) :
    joins (cutNet G x e) (extra b) u v ↔
      (u = hub ∧ v = leaf b) ∨ (u = leaf b ∧ v = hub) := by
  cases u <;> cases v <;> cases b <;>
    simp [joins,cutNet,List.mem_map] <;>  (rename_i a c; cases a <;> cases c <;> decide)

theorem remove_one (L : List α) (e : α) (p : α → Bool) :
    tally (L.filter (fun f => f != e)) p + bit (p e) * tally L (fun f => f == e) =
      tally L p := by
  induction L with
  | nil => simp [tally]
  | cons a t ih =>
    rw [List.filter_cons,tally_cons,tally_cons,Nat.mul_add]
    by_cases h : a = e
    · subst a
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false,beq_self_eq_true]
      have r : bit true = 1 := rfl
      rw [r,Nat.mul_one]
      omega
    · have r : (a == e) = false := by simp [h]
      have q : (a != e) = true := by simp [h]
      rw [if_pos q,tally_cons,r,show bit false = 0 from rfl,Nat.mul_zero]
      omega

theorem trim_len (h : Legal G) (k : Cut G x e) (p : plain G) :
    (trim G x e x).length = 3 := by
  have t := remove_one (G.atV x).edges e (fun _ => true)
  rw [h.once x k.real e k.member] at t
  have a : ∀ L : List α, L.filter (fun _ => true) = L := fun _ => List.filter_eq_self.mpr (by simp)
  have f := k.four
  simp [Cell.d,p x] at f
  simp [bit,tally,a,f] at t
  simp [trim,t]

theorem old_degree (h : Legal G) (k : Cut G x e) (p : plain G) (v : V) :
    ((cutNet G x e).atV (old v)).d = if v = x then 3 else (G.atV v).d := by
  change ((trim G x e v).map orig).length + 0 = _
  rw [List.length_map,Nat.add_zero]
  split
  · subst v; exact trim_len h k p
  · simp_all [trim,Cell.d,plain]

theorem dest_degree (h : Legal G) (k : Cut G x e) (p : plain G) (v : V) (f : α) :
    ((cutNet G x e).atV (dest x e f v)).d = if v = x then 3 else (G.atV v).d := by
  unfold dest
  split
  · rename_i r; simp [r.1]
  · exact old_degree h k p v

theorem cut_once (h : Legal G) (k : Cut G x e) (v : Node V) (hv : v ∈ (cutNet G x e).vs)
    (f : Tag α) (hf : f ∈ ((cutNet G x e).atV v).edges) :
    tally ((cutNet G x e).atV v).edges (fun g => g == f) = 1 := by
  cases v with
  | hub =>
    simp [cutNet] at hf
    rcases hf with rfl|rfl|rfl <;> simp [cutNet,tally]
  | leaf b =>
    simp [cutNet] at hf
    subst f
    simp [cutNet,tally]
  | old v =>
    change f ∈ (trim G x e v).map orig at hf
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hf
    have r := (locate k a (old v)).mp ⟨hv,List.mem_map.mpr ⟨a,ma,rfl⟩⟩
    have t := h.once v r.1 a r.2.1
    change tally ((trim G x e v).map orig) _ = _
    unfold tally
    rw [List.filter_map,List.length_map]
    have eq : ((fun g => g == orig a) ∘ orig) = (fun g => g == a) := by
      funext g; apply Bool.eq_iff_iff.mpr; simp
    rw [eq]
    by_cases q : v = x
    · subst v
      simp [trim,List.mem_filter] at ma
      have u := remove_one (G.atV x).edges e (fun g => g == a)
      have neq := Ne.symm ma.2
      simp [neq,bit,t] at u
      simpa [trim,tally] using u
    · simpa [trim,q,tally] using t

theorem cut_other (h : Legal G) (k : Cut G x e) (v : Node V) (hv : v ∈ (cutNet G x e).vs)
    (f : Tag α) (hf : f ∈ ((cutNet G x e).atV v).edges) :
    ∃ w, joins (cutNet G x e) f v w := by
  cases f with
  | orig f =>
    obtain ⟨m,a,r⟩ := (locate k f v).mp ⟨hv,hf⟩
    obtain ⟨w,j⟩ := h.other _ m _ a
    have t := transport k j
    rw [r] at t
    exact ⟨_,t⟩
  | extra b =>
    cases v with
    | old v => simp [cutNet,List.mem_map] at hf
    | hub => exact ⟨leaf b,(extra_join _ _ _).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    | leaf a =>
      simp [cutNet] at hf
      subst a
      exact ⟨hub,(extra_join _ _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩

theorem cut_unique (h : Legal G) (k : Cut G x e) (f : Tag α) (v w u : Node V)
    (j : joins (cutNet G x e) f v w) (r : joins (cutNet G x e) f v u) : w = u := by
  cases f with
  | orig f =>
    obtain ⟨a,_,s⟩ := project k j
    obtain ⟨b,_,t⟩ := project k r
    rw [h.unique _ _ _ _ a b,t] at s
    exact s.symm
  | extra b =>
    rw [extra_join] at j r
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

theorem cut_simple (h : Legal G) (k : Cut G x e) (f g : Tag α) (v w : Node V)
    (j : joins (cutNet G x e) f v w) (r : joins (cutNet G x e) g v w) : f = g := by
  cases f <;> cases g
  · rw [h.simple _ _ _ _ (project k j).1 (project k r).1]
  · have ne := (project k j).1.2.2.1
    rw [extra_join] at r
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact False.elim (ne rfl)
  · have ne := (project k r).1.2.2.1
    rw [extra_join] at j
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact False.elim (ne rfl)
  · rw [extra_join] at j r
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

theorem cut_admiss (h : Legal G) (k : Cut G x e) (p : plain G)
    (f : Tag α) (v w : Node V) (j : joins (cutNet G x e) f v w) :
    ((cutNet G x e).atV v).d + ((cutNet G x e).atV w).d ≠ 3 := by
  cases f with
  | extra b =>
    rw [extra_join] at j
    rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  | orig f =>
    obtain ⟨a,b,c⟩ := project k j
    have u := dest_degree h k p (back x v) f
    have t := dest_degree h k p (back x w) f
    rw [b] at u
    rw [c] at t
    have pos : ∀ z, f ∈ (G.atV z).edges → 0 < (G.atV z).d := by
      intro z m
      simpa [Cell.d,p z] using List.length_pos_of_mem m
    have l := pos _ a.2.2.2.1
    have m := pos _ a.2.2.2.2
    have d := h.admiss _ _ _ a
    rw [u,t]; split <;> split <;> omega

theorem cut_legal (h : Legal G) (k : Cut G x e) (p : plain G) : Legal (cutNet G x e) := by
  refine ⟨?_,cut_once h k,cut_other h k,cut_unique h k,cut_simple h k,cut_admiss h k p⟩
  intro v m
  have a : ((cutNet G x e).atV v).pad = false := by cases v <;> rfl
  refine ⟨?_,by simp [a]⟩
  cases v with
  | old v =>
    rw [old_degree h k p]
    split
    · decide
    · exact (h.bound v ((old_vertex v).mp m)).1
  | hub => rw [hub_d]; decide
  | leaf => rw [leaf_degree]; decide

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x : V} {e : α}
open Node Tag

def restrictC (c : Tag α → C) (a : α) := c (orig a)

theorem old_hits (c : Tag α → C) (v : V) (i : C) :
    hits c ((cutNet G x e).atV (old v)).edges i =
    hits (restrictC c) (trim G x e v) i := by
  simp [cutNet,hits,List.map_map,Function.comp_def,restrictC]
  rfl

theorem hits_filter (c : α → C) (L : List α) (i : C) :
    hits c L i = tally L (fun f => c f == i) := by
  simp [hits,count,List.filter_map,Function.comp_def,tally]

theorem restored_hits (h : Legal G) (k : Cut G x e) (c : Tag α → C) (i : C) :
    hits (restrictC c) (G.atV x).edges i =
    hits c ((cutNet G x e).atV (old x)).edges i + bit (c (orig e) == i) := by
  have t := remove_one (G.atV x).edges e (fun f => restrictC c f == i)
  rw [h.once x k.real e k.member,Nat.mul_one] at t
  rw [old_hits,hits_filter,hits_filter]
  simpa [trim,restrictC] using t.symm

theorem leaf_hits (p : plain G) (c : α → C) (i : C) (v : V)
    (d : (G.atV v).d = 1) (m : e ∈ (G.atV v).edges) :
    hits c (G.atV v).edges i = bit (c e == i) := by
  simp [Cell.d,p v] at d
  rw [hits_filter]
  generalize (G.atV v).edges = L at *
  cases L with
  | nil => simp at m
  | cons a t =>
    have u : t = [] := List.length_eq_zero_iff.mp (by simpa using d)
    subst t
    simp at m
    subst a; rw [tally_cons]; rfl

theorem hub_hits (c : Tag α → C) (i : C) :
    bit (c (orig e) == i) ≤ hits c ((cutNet G x e).atV hub).edges i := by
  rw [hits_filter]
  change _ ≤ tally (orig e :: [extra false,extra true]) _
  rw [tally_cons]
  exact Nat.le_add_right _ _

theorem even_step (a b z d : Nat) (par : d = 2 ∨ d = 4)
    (t : 2 * a + 2 ≤ 3 + d + 4 * z) (u : b ≤ a + 1) :
    2 * b + 2 ≤ 4 + d + 4 * z := by omega

theorem side (h : Legal G) (k : Cut G x e) (p : plain G)
    {c : Tag α → C} (w : Good (cutNet G x e) c) {f : α} {y : V}
    (j : joins G f x y) (i : C) :
    2 * (hits (restrictC c) (G.atV x).edges i + hits (restrictC c) (G.atV y).edges i) + 2 ≤
      (G.atV x).d + (G.atV y).d + 4 * bit (restrictC c f == i) := by
  have yx := Ne.symm j.2.2.1
  have atY : ((cutNet G x e).atV (old y)).d = (G.atV y).d := by
    simp [old_degree h k p,yx]
  have atX : ((cutNet G x e).atV (old x)).d = 3 := by simp [old_degree h k p]
  have hy : hits c ((cutNet G x e).atV (old y)).edges i =
      hits (restrictC c) (G.atV y).edges i := by simp [old_hits,trim,yx]
  have t := w.2 _ _ _ (transport k j) i
  rw [show dest x e f y = old y by simp [dest,yx],atY,hy] at t
  rw [restored_hits h k c i,k.four]
  by_cases same : f = e
  · subst f
    rw [show dest x e e x = hub by simp [dest],hub_d] at t
    have cap := w.1 (old x) ((old_vertex x).mpr k.real) atX i
    have d := (h.bound y j.2.1).1
    have pos : 0 < (G.atV y).d := by
      simpa [Cell.d,p y] using List.length_pos_of_mem j.2.2.2.2
    by_cases par : (G.atV y).d = 2 ∨ (G.atV y).d = 4
    · apply even_step _ _ _ _ par t
      have u := hub_hits (G := G) (x := x) (e := e) c i
      omega
    · have low : hits (restrictC c) (G.atV y).edges i ≤ 1 := by
        by_cases d3 : (G.atV y).d = 3
        · rw [← hy]
          exact w.1 _ ((old_vertex y).mpr j.2.1) (atY.trans d3) i
        · rw [leaf_hits p _ _ _ (by omega) j.2.2.2.2]
          unfold bit; split <;> decide
      have low1 := leaf_hits p (restrictC c) i y (e := e)
      by_cases d1 : (G.atV y).d = 1
      · rw [low1 d1 j.2.2.2.2]
        unfold restrictC
        omega
      · change _ ≤ _ + 4 * bit (c (orig e) == i)
        omega
  · rw [show dest x e f x = old x by simp [dest,same],atX] at t
    apply even_step _ _ _ _ (k.parity _ _ j same) t
    have u : bit (c (orig e) == i) ≤ 1 := by unfold bit; split <;> decide
    omega

theorem rejoin (h : Legal G) (k : Cut G x e) (p : plain G)
    {c : Tag α → C} (w : Good (cutNet G x e) c) : Good G (restrictC c) := by
  constructor
  · intro v m d i
    have vx : v ≠ x := by intro r; subst v; have := k.four; omega
    have u := w.1 (old v) ((old_vertex v).mpr m)
      (by rw [old_degree h k p,if_neg vx,d]) i
    simpa [old_hits,trim,vx] using u
  · intro f v u j i
    by_cases vx : v = x
    · subst v; exact side h k p w j i
    by_cases ux : u = x
    · subst u
      have j' : joins G f x v := ⟨j.2.1,j.1,Ne.symm j.2.2.1,j.2.2.2.2,j.2.2.2.1⟩
      rw [Nat.add_comm (hits _ (G.atV v).edges _),Nat.add_comm (G.atV v).d]
      exact side h k p w j' i
    have t := w.2 _ _ _ (transport k j) i
    simpa [dest,old_hits,trim,vx,ux,old_degree h k p,restrictC] using t

def highs (G : Net V α) := tally G.vs (fun v => (G.atV v).d == 4)

theorem tally_less (L : List V) (x : V) (q : V → Bool) (mx : x ∈ L) (qx : q x = true) :
    tally L (fun v => q v && v != x) < tally L q := by
  have weak : ∀ t : List V, tally t (fun v => q v && v != x) ≤ tally t q := by
    intro t
    induction t with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      rw [tally_cons,tally_cons]
      apply Nat.add_le_add _ ih
      cases q a <;> cases (a != x) <;> decide
  induction L with
  | nil => simp at mx
  | cons a t ih =>
    rw [tally_cons,tally_cons]
    rcases List.mem_cons.mp mx with rfl|u
    · rw [qx]
      have r := weak t
      simp [bit]; omega
    · specialize ih u
      by_cases r : a = x
      · subst a; simp [qx,bit]; omega
      · have d : (a != x) = true := by simp [r]
        rw [d,Bool.and_true]; omega

theorem fewer (h : Legal G) (k : Cut G x e) (p : plain G) :
    highs (cutNet G x e) < highs G := by
  have q : ∀ v, (((cutNet G x e).atV (old v)).d == 4) =
      (((G.atV v).d == 4) && v != x) := by
    intro v
    by_cases t : v = x <;> simp [old_degree h k p,t]
  have z := tally_less G.vs x (fun v => (G.atV v).d == 4) k.real (by simp [k.four])
  unfold highs tally
  change ((hub :: leaf false :: leaf true :: G.vs.map old).filter
    (fun v => ((cutNet G x e).atV v).d == 4)).length < _
  simp only [List.filter_cons,hub_d,leaf_degree]
  simpa [List.filter_map,Function.comp_def,q,tally] using z

def Sparse : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (G : Net V α), Legal G → plain G → (∀ x e, ¬ Cut G x e) → ∃ c, Good G c

theorem sparse_induction (core : Sparse) (m : Nat) :
    ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
      (G : Net V α), Legal G → plain G → highs G ≤ m → ∃ c, Good G c := by
  induction m with
  | zero =>
    intro V α _ _ _ _ G h p t
    apply core _ _ G h p
    intro x e k
    have := fewer h k p
    omega
  | succ m ih =>
    intro V α _ _ _ _ G h p t
    by_cases reduce : ∃ x e, Cut G x e
    · obtain ⟨x,e,k⟩ := reduce
      have u := fewer h k p
      have r : plain (cutNet G x e) := by intro v; cases v <;> rfl
      obtain ⟨c,w⟩ := ih _ _ _ (cut_legal h k p) r (by omega)
      exact ⟨_,rejoin h k p w⟩
    · exact core _ _ G h p (fun x e k => reduce ⟨x,e,k⟩)

theorem of_sparse (core : Sparse) : Conjecture14 := by
  apply of_maxFour
  intro V α _ _ _ _ G h p
  exact sparse_induction core (highs G) V α G h p (Nat.le_refl _)

def OddNeighbour (G : Net V α) (x : V) (f : α) (v : V) :=
  joins G f x v ∧ ((G.atV v).d = 1 ∨ (G.atV v).d = 3)

def TwoOdd (G : Net V α) :=
  ∀ x ∈ G.vs, (G.atV x).d = 4 → ∃ f g v w, f ≠ g ∧ v ≠ w ∧
    OddNeighbour G x f v ∧ OddNeighbour G x g w

theorem two_odd (h : Legal G) (p : plain G) (s : ∀ x e, ¬ Cut G x e) : TwoOdd G := by
  intro v m d
  have pick : ∀ e ∈ (G.atV v).edges, ∃ f y, f ≠ e ∧ OddNeighbour G v f y := by
    intro a ma
    apply Classical.byContradiction
    intro none
    apply s v a
    refine ⟨m,ma,d,?_⟩
    intro f y j ne
    have t := (h.bound y j.2.1).1
    have pos : 0 < (G.atV y).d := by
      simpa [Cell.d,p y] using List.length_pos_of_mem j.2.2.2.2
    have bad : ¬ ((G.atV y).d = 1 ∨ (G.atV y).d = 3) :=
      fun r => none ⟨f,y,ne,j,r⟩
    omega
  have start : ∃ f, f ∈ (G.atV v).edges := by
    cases t : (G.atV v).edges with
    | nil => simp [Cell.d,p v,t] at d
    | cons a t => exact ⟨a,by simp⟩
  obtain ⟨a,ma⟩ := start
  obtain ⟨f,y,_,fy⟩ := pick a ma
  obtain ⟨g,z,ne,gz⟩ := pick f fy.1.2.2.2.1
  refine ⟨g,f,z,y,ne,?_,gz,fy⟩
  intro r
  subst z
  exact ne (h.simple g f v y gz.1 fy.1)

def Residual : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (G : Net V α), Legal G → plain G → TwoOdd G → ∃ c, Good G c

theorem of_residual (core : Residual) : Conjecture14 := by
  apply of_sparse
  intro V α _ _ _ _ G h p s
  exact core V α G h p (two_odd h p s)

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x y : V} {e : α}

theorem flip_join {v w : V} {f : α} (j : joins G f v w) : joins G f w v :=
  ⟨j.2.1,j.1,Ne.symm j.2.2.1,j.2.2.2.2,j.2.2.2.1⟩

theorem ends (h : Legal G) (j : joins G e x y) {v : V} (m : v ∈ G.vs)
    (a : e ∈ (G.atV v).edges) : v = x ∨ v = y := by
  by_cases r : v = x
  · exact Or.inl r
  · exact Or.inr (h.unique e x v y ⟨j.1,m,Ne.symm r,j.2.2.2.1,a⟩ j)

def eraseEdge (G : Net V α) (e : α) : Net V α where
  vs := G.vs
  atV v := ⟨(G.atV v).edges.filter (fun a => a != e),false⟩

@[simp] theorem erase_mem {a : α} {v : V} :
    a ∈ ((eraseEdge G e).atV v).edges ↔ a ∈ (G.atV v).edges ∧ a ≠ e := by
  simp [eraseEdge,List.mem_filter]

theorem erase_join {v w : V} {a : α} :
    joins (eraseEdge G e) a v w ↔ joins G a v w ∧ a ≠ e := by
  constructor
  · rintro ⟨mv,mw,n,u,t⟩
    exact ⟨⟨mv,mw,n,(erase_mem.mp u).1,(erase_mem.mp t).1⟩,(erase_mem.mp u).2⟩
  · rintro ⟨⟨mv,mw,n,u,t⟩,r⟩
    exact ⟨mv,mw,n,erase_mem.mpr ⟨u,r⟩,erase_mem.mpr ⟨t,r⟩⟩

theorem away (h : Legal G) (p : plain G) (j : joins G e x y) {v : V}
    (m : v ∈ G.vs) (a : v ≠ x) (b : v ≠ y) : (eraseEdge G e).atV v = G.atV v := by
  have t : ((G.atV v).edges.filter (fun f => f != e)) = (G.atV v).edges := by
    apply List.filter_eq_self.mpr
    intro f mf
    apply bne_iff_ne.mpr
    intro r
    subst f
    exact (ends h j m mf).elim a b
  simp [eraseEdge,t,← p v]

theorem lower (h : Legal G) (p : plain G) {v : V} (m : v ∈ G.vs)
    (a : e ∈ (G.atV v).edges) : ((eraseEdge G e).atV v).d + 1 = (G.atV v).d := by
  have t := remove_one (G.atV v).edges e (fun _ => true)
  rw [h.once v m e a] at t
  have alltrue : ∀ L : List α, L.filter (fun _ => true) = L := fun _ => List.filter_eq_self.mpr (by simp)
  simpa [tally,bit,alltrue,eraseEdge,Cell.d,p v] using t

structure Pendant (G : Net V α) (e : α) (x y : V) : Prop where
  edge : joins G e x y
  four : (G.atV x).d = 4
  one : (G.atV y).d = 1

theorem lower_x (h : Legal G) (p : plain G) (t : Pendant G e x y) :
    ((eraseEdge G e).atV x).d = 3 := by
  have r := lower h p t.edge.1 t.edge.2.2.2.1
  have s := t.four
  omega

theorem lower_y (h : Legal G) (p : plain G) (t : Pendant G e x y) :
    ((eraseEdge G e).atV y).d = 0 := by
  have r := lower h p t.edge.2.1 t.edge.2.2.2.2
  have s := t.one
  omega

theorem alive (h : Legal G) (p : plain G) (t : Pendant G e x y)
    {v w : V} {a : α} (j : joins (eraseEdge G e) a v w) :
    v ≠ y ∧ 0 < ((eraseEdge G e).atV v).d ∧
    ((eraseEdge G e).atV v).d = if v = x then 3 else (G.atV v).d := by
  have r := List.length_pos_of_mem j.2.2.2.1
  have pos : 0 < ((eraseEdge G e).atV v).d := by unfold Cell.d; omega
  have q : v ≠ y := by intro m; subst v; have := lower_y h p t; omega
  refine ⟨q,pos,?_⟩
  split
  · subst v; exact lower_x h p t
  · rw [away h p t.edge j.1 (by assumption) q]

theorem erase_legal (h : Legal G) (p : plain G) (t : Pendant G e x y) :
    Legal (eraseEdge G e) := by
  constructor
  · intro v m
    refine ⟨?_,by simp [eraseEdge]⟩
    have r := (h.bound v m).1
    have s := List.length_filter_le (fun a => a != e) (G.atV v).edges
    simp [Cell.d,p v] at r
    simp [Cell.d,eraseEdge]; omega
  · intro v m f mf
    obtain ⟨a,b⟩ := erase_mem.mp mf
    have u := remove_one (G.atV v).edges e (fun g => g == f)
    rw [h.once v m f a] at u
    simpa [bit,Ne.symm b,eraseEdge] using u
  · intro v m f mf
    obtain ⟨a,b⟩ := erase_mem.mp mf
    obtain ⟨w,j⟩ := h.other v m f a
    exact ⟨w,erase_join.mpr ⟨j,b⟩⟩
  · exact fun _ _ _ _ a b => h.unique _ _ _ _ (erase_join.mp a).1 (erase_join.mp b).1
  · exact fun _ _ _ _ a b => h.simple _ _ _ _ (erase_join.mp a).1 (erase_join.mp b).1
  · intro f v w j
    obtain ⟨_,pv,dv⟩ := alive h p t j
    obtain ⟨_,pw,dw⟩ := alive h p t (flip_join j)
    have r := h.admiss _ _ _ (erase_join.mp j).1
    by_cases a : v = x <;> by_cases b : w = x <;> simp only [a,b,if_true,if_false] at dv dw <;> subst_vars <;> omega
theorem fresh (L : List C) (h : L.length = 3) : ∃ t : C, t ∉ L := by
  have three : ∀ a b d : C, ¬ ∀ t : C, t ∈ [a,b,d] := by decide
  match L with
  | [a,b,d] => exact Classical.byContradiction (fun u => three a b d (fun t => Classical.byContradiction (fun r => u ⟨t,r⟩)))
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

def colourAt (c : α → C) (e : α) (t : C) (f : α) := if f = e then t else c f

theorem same_hits (c : α → C) (t i : C) (v : V) :
    hits (colourAt c e t) ((eraseEdge G e).atV v).edges i =
      hits c ((eraseEdge G e).atV v).edges i := by
  unfold hits
  rw [(List.map_inj_left (f := colourAt c e t) (g := c)
    (l := ((eraseEdge G e).atV v).edges)).mpr (fun f m => if_neg (erase_mem.mp m).2)]

theorem add_hits (h : Legal G) {v : V} (m : v ∈ G.vs) (a : e ∈ (G.atV v).edges)
    (c : α → C) (t i : C) :
    hits (colourAt c e t) (G.atV v).edges i =
      hits c ((eraseEdge G e).atV v).edges i + bit (t == i) := by
  rw [← same_hits c t i v,hits_filter,hits_filter]
  have z := remove_one (G.atV v).edges e (fun f => colourAt c e t f == i)
  rw [h.once v m e a,Nat.mul_one,show colourAt c e t e = t from if_pos rfl] at z
  exact z.symm

theorem not_hit {L : List C} {t : C} (m : t ∉ L) : count L t = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro i hi eq
  have s : i = t := eq_of_beq eq
  subst i; exact m hi

theorem add_light (h : Legal G) (p : plain G) (t : Pendant G e x y)
    {c : α → C} (w : Good (eraseEdge G e) c) :
    ∃ b : C, ∀ i, hits (colourAt c e b) (G.atV x).edges i ≤ 1 := by
  have r := lower_x h p t
  have len : (((eraseEdge G e).atV x).edges.map c).length = 3 := by
    simpa [Cell.d,eraseEdge] using r
  obtain ⟨b,mb⟩ := fresh _ len
  refine ⟨b,?_⟩
  intro i
  rw [add_hits h t.edge.1 t.edge.2.2.2.1]
  by_cases a : b = i
  · subst i
    unfold hits
    simp [not_hit mb,bit]
  · simpa [bit,a] using w.1 x t.edge.1 r i

theorem no_change (h : Legal G) (p : plain G) (t : Pendant G e x y)
    {v : V} (mv : v ∈ G.vs) (nx : v ≠ x) (ny : v ≠ y)
    (c : α → C) (b i : C) :
    hits (colourAt c e b) (G.atV v).edges i = hits c ((eraseEdge G e).atV v).edges i := by
  have r := same_hits (G := G) (e := e) c b i v
  rwa [away h p t.edge mv nx ny] at r ⊢

def testEdge (G : Net V α) (c : α → C) (f : α) (v w : V) (i : C) :=
  2 * (hits c (G.atV v).edges i + hits c (G.atV w).edges i) + 2 ≤
    (G.atV v).d + (G.atV w).d + 4 * bit (c f == i)

theorem reverse_test {c : α → C} {v u : V} {f : α} {i : C} (s : testEdge G c f v u i) :
    testEdge G c f u v i := by
  unfold testEdge at *
  omega

theorem leaf_test (p : plain G) (t : Pendant G e x y) (c : α → C)
    (lightX : ∀ i, hits c (G.atV x).edges i ≤ 1) (i : C) : testEdge G c e x y i := by
  unfold testEdge
  rw [t.four,t.one,leaf_hits p c i y t.one t.edge.2.2.2.2]
  specialize lightX i
  omega

theorem near_test (h : Legal G) (p : plain G) (t : Pendant G e x y)
    {c : α → C} (w : Good (eraseEdge G e) c) (b : C)
    (lightX : ∀ i, hits (colourAt c e b) (G.atV x).edges i ≤ 1)
    {v : V} {f : α} (j : joins G f x v) (ne : f ≠ e) (i : C) :
    testEdge G (colourAt c e b) f x v i := by
  have z := erase_join.mpr ⟨j,ne⟩
  have ny := (alive h p t (flip_join z)).1
  have nx := Ne.symm j.2.2.1
  have a := w.2 _ _ _ z i
  rw [lower_x h p t,away h p t.edge j.2.1 nx ny] at a
  have same := no_change h p t j.2.1 nx ny c b i
  rw [away h p t.edge j.2.1 nx ny] at same
  unfold testEdge
  rw [t.four]
  by_cases par : (G.atV v).d = 2 ∨ (G.atV v).d = 4
  · rw [same,show colourAt c e b f = c f from if_neg ne]
    apply even_step _ _ _ _ par a
    rw [add_hits h t.edge.1 t.edge.2.2.2.1]
    have r : bit (b == i) ≤ 1 := by unfold bit; split <;> decide
    omega
  · specialize lightX i
    by_cases one : (G.atV v).d = 1
    · rw [leaf_hits p _ _ v one j.2.2.2.2,one]
      omega
    · have r := (h.bound v j.2.1).1
      have pos : 0 < (G.atV v).d := by
        simpa [Cell.d,p v] using List.length_pos_of_mem j.2.2.2.2
      have d : (G.atV v).d = 3 := by omega
      have u := w.1 v j.2.1 (by rwa [away h p t.edge j.2.1 nx ny]) i
      rw [away h p t.edge j.2.1 nx ny] at u
      omega

theorem attach (h : Legal G) (p : plain G) (t : Pendant G e x y)
    {c : α → C} (w : Good (eraseEdge G e) c) : ∃ c', Good G c' := by
  obtain ⟨b,lightX⟩ := add_light h p t w
  refine ⟨colourAt c e b,?_,?_⟩
  · intro v m d i
    have nx : v ≠ x := by intro r; subst v; have := t.four; omega
    have ny : v ≠ y := by intro r; subst v; have := t.one; omega
    rw [no_change h p t m nx ny]
    exact w.1 v m (by rwa [away h p t.edge m nx ny]) i
  · intro f v u j i
    by_cases ne : f = e
    · subst f
      rcases ends h t.edge j.1 j.2.2.2.1 with rfl|rfl
      · have r := h.unique _ _ _ _ t.edge j
        subst u; exact leaf_test p t _ lightX i
      · have r := h.unique _ _ _ _ (flip_join t.edge) j
        subst u; exact reverse_test (leaf_test p t _ lightX i)
    by_cases vx : v = x
    · subst v; exact near_test h p t w b lightX j ne i
    by_cases ux : u = x
    · subst u; exact reverse_test (near_test h p t w b lightX (flip_join j) ne i)
    have z := erase_join.mpr ⟨j,ne⟩
    have vy := (alive h p t z).1
    have uy := (alive h p t (flip_join z)).1
    rw [no_change h p t j.1 vx vy,no_change h p t j.2.1 ux uy,
        show colourAt c e b f = c f from if_neg ne]
    have a := w.2 _ _ _ z i
    rw [away h p t.edge j.1 vx vy,away h p t.edge j.2.1 ux uy] at a ⊢
    exact a

theorem degree_change (h : Legal G) (p : plain G) (t : Pendant G e x y)
    (v : V) (m : v ∈ G.vs) :
    ((eraseEdge G e).atV v).d = 4 ↔ (G.atV v).d = 4 ∧ v ≠ x := by
  by_cases a : v = x
  · subst v; simp [lower_x h p t]
  by_cases b : v = y
  · subst v; simp [lower_y h p t,t.one]
  rw [away h p t.edge m a b]
  simp [a]

theorem fewer_pendant (h : Legal G) (p : plain G) (t : Pendant G e x y) :
    highs (eraseEdge G e) < highs G := by
  have a := tally_less G.vs x (fun v => (G.atV v).d == 4) t.edge.1 (by simp [t.four])
  have r : G.vs.filter (fun v => ((eraseEdge G e).atV v).d == 4) =
      G.vs.filter (fun v => ((G.atV v).d == 4) && v != x) := by
    apply List.filter_congr
    intro v m
    apply Bool.eq_iff_iff.mpr
    simp [degree_change h p t v m]
  unfold highs tally
  change (G.vs.filter _).length < _
  rw [r]
  exact a

theorem keep_odd (h : Legal G) (p : plain G) (t : Pendant G e x y)
    {v z : V} {f : α} (d : (G.atV v).d = 4) (nx : v ≠ x)
    (r : OddNeighbour G v f z) : OddNeighbour (eraseEdge G e) v f z := by
  have ne : f ≠ e := by
    intro a; subst f
    rcases ends h t.edge r.1.1 r.1.2.2.2.1 with m|m
    · exact nx m
    · subst v; have := t.one; omega
  have j := erase_join.mpr ⟨r.1,ne⟩
  have u := (alive h p t (flip_join j)).2.2
  refine ⟨j,?_⟩
  rw [u]; split
  · exact Or.inr rfl
  · exact r.2

theorem preserve_odd (h : Legal G) (p : plain G) (t : Pendant G e x y)
    (a : TwoOdd G) : TwoOdd (eraseEdge G e) := by
  intro v m d
  obtain ⟨u,nx⟩ := (degree_change h p t v m).mp d
  obtain ⟨f,g,r,s,ne,ns,l,k⟩ := a v m u
  exact ⟨f,g,r,s,ne,ns,keep_odd h p t u nx l,keep_odd h p t u nx k⟩

def TwoCubic (G : Net V α) :=
  ∀ x ∈ G.vs, (G.atV x).d = 4 → ∃ f g v w, f ≠ g ∧ v ≠ w ∧
    joins G f x v ∧ (G.atV v).d = 3 ∧ joins G g x w ∧ (G.atV w).d = 3

theorem no_pendant (a : TwoOdd G) (r : ¬ ∃ e x y, Pendant G e x y) : TwoCubic G := by
  intro v m d
  obtain ⟨f,g,w,u,ne,ns,⟨j,l⟩,⟨k,s⟩⟩ := a v m d
  exact ⟨f,g,w,u,ne,ns,j,l.resolve_left (fun t => r ⟨f,v,w,j,d,t⟩),k,
    s.resolve_left (fun t => r ⟨g,v,u,k,d,t⟩)⟩

def CubicCore : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (G : Net V α), Legal G → plain G → TwoCubic G → (¬ ∃ e x y, Pendant G e x y) →
    ∃ c, Good G c

theorem pendant_induction (core : CubicCore) (m : Nat) (h : Legal G) (p : plain G)
    (a : TwoOdd G) (u : highs G ≤ m) : ∃ c, Good G c := by
  induction m generalizing G with
  | zero =>
    have r : ¬ ∃ e x y, Pendant G e x y := by
      rintro ⟨e,x,y,t⟩
      have := fewer_pendant h p t
      omega
    exact core _ _ G h p (no_pendant a r) r
  | succ m ih =>
    by_cases q : ∃ e x y, Pendant G e x y
    · obtain ⟨e,x,y,t⟩ := q
      have := fewer_pendant h p t
      obtain ⟨c,w⟩ := ih (erase_legal h p t) (fun _ => rfl) (preserve_odd h p t a) (by omega)
      exact attach h p t w
    · exact core _ _ G h p (no_pendant a q) q

theorem of_cubicCore (core : CubicCore) : Conjecture14 := by
  apply of_residual
  intro V α _ _ _ _ G h p a
  exact pendant_induction core (highs G) h p a (Nat.le_refl _)

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x y v w : V} {e f : α} {c : α → C}

def off (G : Net V α) (c : α → C) (x : V) (e : α) (i : C) :=
  hits c ((eraseEdge G e).atV x).edges i

theorem hits_decomp (h : Legal G) (m : x ∈ G.vs) (a : e ∈ (G.atV x).edges)
    (c : α → C) (i : C) : hits c (G.atV x).edges i = off G c x e i + bit (c e == i) := by
  have t := remove_one (G.atV x).edges e (fun f => c f == i)
  rw [h.once x m e a,Nat.mul_one] at t
  unfold off
  rw [hits_filter,hits_filter]
  exact t.symm

theorem test_iff (h : Legal G) (j : joins G f x y) (c : α → C) (i : C) :
    testEdge G c f x y i ↔
    2 * (off G c x f i + off G c y f i) + 2 ≤ (G.atV x).d + (G.atV y).d := by
  unfold testEdge
  rw [hits_decomp h j.1 j.2.2.2.1,hits_decomp h j.2.1 j.2.2.2.2]
  omega

theorem palette_sum (L : List α) (c : α → C) :
    hits c L 0 + hits c L 1 + hits c L 2 + hits c L 3 = L.length := by
  have r : ∀ i : C, bit (i == 0) + bit (i == 1) + bit (i == 2) + bit (i == 3) = 1 := by decide
  simp only [hits_filter]
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [tally_cons,List.length_cons]
    have := r (c a)
    omega

def Interior (G : Net V α) (e : α) := ∃ x y, joins G e x y ∧
  (G.atV x).d = 2 ∧ (G.atV y).d = 2

def Port (G : Net V α) (e : α) (x : V) (f : α) (v : V) :=
  (G.atV x).d = 2 ∧ e ∈ (G.atV x).edges ∧ f ≠ e ∧ joins G f x v

theorem port_exists (p : plain G) (h : Legal G) (mx : x ∈ G.vs)
    (d : (G.atV x).d = 2) (m : e ∈ (G.atV x).edges) :
    ∃ f v, Port G e x f v := by
  have len := lower h p mx m
  have ne : ((eraseEdge G e).atV x).edges ≠ [] := by
    intro a; rw [d] at len; unfold Cell.d at len; rw [a,show ((eraseEdge G e).atV x).pad = false from rfl] at len; simp at len
  obtain ⟨f,r⟩ : ∃ f, f ∈ ((eraseEdge G e).atV x).edges := by
    cases t : ((eraseEdge G e).atV x).edges with
    | nil => contradiction
    | cons a l => exact ⟨a,by simp⟩
  obtain ⟨z,u⟩ := erase_mem.mp r
  obtain ⟨v,j⟩ := h.other x mx f z
  exact ⟨f,v,d,m,u,j⟩

theorem one_list {L : List α} {a : α} (d : L.length = 1) (m : a ∈ L) :
    L = [a] := by
  cases L with
  | nil => simp at m
  | cons b t =>
    have u : t = [] := List.length_eq_zero_iff.mp (by simpa using d)
    subst t; simp at m; subst b; rfl

theorem port_one (p : plain G) (h : Legal G) (r : Port G e x f v) :
    ((eraseEdge G f).atV x).edges = [e] := by
  apply one_list _ (erase_mem.mpr ⟨r.2.1,Ne.symm r.2.2.1⟩)
  have t := lower h p r.2.2.2.1 r.2.2.2.2.2.2.1
  rw [r.1] at t
  simpa [Cell.d,eraseEdge] using t

theorem port_unique (p : plain G) (h : Legal G) (r : Port G e x f v)
    {g : α} (s : Port G e x g w) : f = g ∧ v = w := by
  have a : ((eraseEdge G e).atV x).edges = [f] := by
    apply one_list _ (erase_mem.mpr ⟨r.2.2.2.2.2.2.1,r.2.2.1⟩)
    have t := lower h p r.2.2.2.1 r.2.1
    rw [r.1] at t
    simpa [Cell.d,eraseEdge] using t
  have b : g ∈ ((eraseEdge G e).atV x).edges := erase_mem.mpr ⟨s.2.2.2.2.2.2.1,s.2.2.1⟩
  rw [a,List.mem_singleton] at b
  subst g
  exact ⟨rfl,h.unique _ _ _ _ r.2.2.2 s.2.2.2⟩

theorem outside_port (h : Legal G) (r : Port G e x f v) :
    e ∉ (G.atV v).edges := by
  intro m
  have j := r.2.2.2
  exact r.2.2.1 (h.simple _ _ _ _ j ⟨j.1,j.2.1,j.2.2.1,r.2.1,m⟩)

theorem port_test (p : plain G) (h : Legal G) (r : Port G e x f v)
    (c : α → C) (i : C) : testEdge G c f x v i ↔
    2 * (bit (c e == i) + off G c v f i) ≤ (G.atV v).d := by
  rw [test_iff h r.2.2.2,r.1]
  have z : off G c x f i = bit (c e == i) := by
    unfold off
    rw [port_one p h r,hits_filter,tally_cons]; rfl
  rw [z]
  omega

def BranchCap (G : Net V α) (c : α → C) :=
  ∀ v ∈ G.vs, ∀ i, ((G.atV v).d = 3 → hits c (G.atV v).edges i ≤ 1) ∧
                   ((G.atV v).d = 4 → hits c (G.atV v).edges i ≤ 2)

def Joint (G : Net V α) (c : α → C) :=
  ∀ e x y, joins G e x y → ∀ f v g w, Port G e x f v → Port G e y g w →
    (G.atV v).d = 3 → (G.atV w).d = 3 →
    ∃ b, off G c v f b = 0 ∧ off G c w g b = 0

def price (d a : Nat) := if d = 4 then a else 2 * a

def total (q : C → Nat) := q 0 + q 1 + q 2 + q 3

def weight (G : Net V α) (c : α → C) (v : V) (f : α) (i : C) :=
  price (G.atV v).d (off G c v f i)

theorem port_degrees (h : Legal G) (p : plain G) (r : Port G e x f v) :
    2 ≤ (G.atV v).d ∧ (G.atV v).d ≤ 4 := by
  have j := r.2.2.2
  have a := (h.bound v j.2.1).1
  have b := h.admiss _ _ _ j
  have t := r.1
  have l : 0 < (G.atV v).d := by simpa [Cell.d,p v] using List.length_pos_of_mem j.2.2.2.2
  omega

theorem port_sum (h : Legal G) (p : plain G) (r : Port G e x f v) (c : α → C) :
    off G c v f 0 + off G c v f 1 + off G c v f 2 + off G c v f 3 + 1 = (G.atV v).d := by
  have j := r.2.2.2
  have a := lower h p j.2.1 j.2.2.2.2
  unfold off
  rw [palette_sum]
  simpa [Cell.d,eraseEdge] using a

theorem price_bound (h : Legal G) (p : plain G) (r : Port G e x f v) (c : α → C) :
    total (weight G c v f) ≤ if (G.atV v).d = 3 then 4 else 3 := by
  have u := port_sum h p r c
  obtain ⟨l,d⟩ := port_degrees h p r
  unfold total weight price
  split <;> split <;> omega

theorem port_cap (h : Legal G) (p : plain G) (r : Port G e x f v) (a : BranchCap G c)
    (i : C) : 2 * off G c v f i ≤ (G.atV v).d := by
  have j := r.2.2.2
  obtain ⟨d,b⟩ := port_degrees h p r
  obtain ⟨q,s⟩ := a v j.2.1 i
  have u := hits_decomp h j.2.1 j.2.2.2.2 c i
  have t := lower h p j.2.1 j.2.2.2.2
  have l : off G c v f i ≤ ((eraseEdge G f).atV v).d := by
    unfold off Cell.d
    rw [hits_filter]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_add_right _ _)
  omega

theorem affordable (l m : C → Nat) (h : total l + total m < 8) :
    ∃ i, l i < 2 ∧ m i < 2 := by
  apply Classical.byContradiction
  intro t
  have a : ∀ i, 2 ≤ l i + m i := by
    intro i
    have b : ¬ (l i < 2 ∧ m i < 2) := fun r => t ⟨i,r⟩
    omega
  have h0 := a 0
  have h1 := a 1
  have h2 := a 2
  have h3 := a 3
  unfold total at h
  omega

theorem choose_inside (h : Legal G) (p : plain G) (a : Joint G c) (j : joins G e x y)
    {g : α} (r : Port G e x f v) (s : Port G e y g w) :
    ∃ i, weight G c v f i < 2 ∧ weight G c w g i < 2 := by
  by_cases t : (G.atV v).d = 3 ∧ (G.atV w).d = 3
  · obtain ⟨i,u,l⟩ := a e x y j f v g w r s t.1 t.2
    exact ⟨i,by simp [weight,price,u,l,t.1,t.2]⟩
  · apply affordable
    have u := price_bound h p r c
    have l := price_bound h p s c
    split at u <;> split at l <;> omega

theorem off_agree {c' : α → C} (i : C)
    (m : ∀ a ∈ (G.atV x).edges, a ≠ f → c' a = c a) :
    off G c' x f i = off G c x f i := by
  unfold off hits
  have q : ∀ a ∈ ((eraseEdge G f).atV x).edges, c' a = c a :=
    fun a r => m a (erase_mem.mp r).1 (erase_mem.mp r).2
  rw [List.map_inj_left.mpr q]

theorem apply_choice (h : Legal G) (p : plain G) (a : BranchCap G c)
    (r : Port G e x f v) {b : C} (u : weight G c v f b < 2) (i : C) :
    testEdge G (colourAt c e b) f x v i := by
  rw [port_test p h r,show colourAt c e b e = b from if_pos rfl]
  have no := outside_port h r
  have m : ∀ z ∈ (G.atV v).edges, z ≠ f → colourAt c e b z = c z := by
    intro z mz _
    exact if_neg (by intro eq; subst z; exact no mz)
  rw [off_agree i m]
  have d := port_degrees h p r
  by_cases t : b = i
  · subst i
    unfold weight price at u
    rw [show bit (b == b) = 1 by simp [bit]]
    split at u <;> omega
  · rw [show bit (b == i) = 0 by simp [bit,t],Nat.zero_add]
    exact port_cap h p r a i

def Touch (G : Net V α) (e f : α) (v w : V) :=
  f ≠ e ∧ (e ∈ (G.atV v).edges ∨ e ∈ (G.atV w).edges)

def Pending (G : Net V α) (c : α → C) (L : List α) :=
  ∀ f v w, joins G f v w → (∀ e ∈ L, Interior G e → ¬ Touch G e f v w) →
    ∀ i, testEdge G c f v w i

def Boundary (G : Net V α) (c : α → C) :=
  BranchCap G c ∧ Joint G c ∧
  ∀ f v w, joins G f v w → (∀ e, Interior G e → ¬ Touch G e f v w) →
    ∀ i, testEdge G c f v w i

theorem updated (h : Legal G) (j : joins G e x y)
    (dx : (G.atV x).d = 2) (dy : (G.atV y).d = 2) (b : C)
    (m : v ∈ G.vs) (d : (G.atV v).d ≠ 2) :
    ∀ f ∈ (G.atV v).edges, colourAt c e b f = c f := by
  intro f mf
  apply if_neg
  intro a
  subst f
  rcases ends h j m mf with rfl|rfl <;> contradiction

theorem stable_update (h : Legal G) (j : joins G e x y)
    (dx : (G.atV x).d = 2) (dy : (G.atV y).d = 2) (b : C)
    (a : BranchCap G c) (u : Joint G c) :
    BranchCap G (colourAt c e b) ∧ Joint G (colourAt c e b) := by
  constructor
  · intro v m i
    by_cases t : (G.atV v).d = 2
    · simp [t]
    · have r := updated (c := c) h j dx dy b m t
      unfold hits
      rw [List.map_inj_left.mpr r]
      exact a v m i
  · intro z l r k f v g w s t dv dw
    obtain ⟨i,p,q⟩ := u z l r k f v g w s t dv dw
    have mv := updated (c := c) h j dx dy b s.2.2.2.2.1 (by omega)
    have mw := updated (c := c) h j dx dy b t.2.2.2.2.1 (by omega)
    refine ⟨i,?_,?_⟩
    · rw [off_agree (f := f) i (fun z hz _ => mv z hz),p]
    · rw [off_agree (f := g) i (fun z hz _ => mw z hz),q]

theorem untouched (h : Legal G) (j : joins G f v w) (b i : C)
    (u : ¬ Touch G e f v w) (ok : testEdge G c f v w i) :
    testEdge G (colourAt c e b) f v w i := by
  have left : ∀ a ∈ (G.atV v).edges, a ≠ f → colourAt c e b a = c a := by
    intro a ma ne
    apply if_neg
    intro r; subst a
    exact u ⟨Ne.symm ne,Or.inl ma⟩
  have right : ∀ a ∈ (G.atV w).edges, a ≠ f → colourAt c e b a = c a := by
    intro a ma ne
    apply if_neg
    intro r; subst a
    exact u ⟨Ne.symm ne,Or.inr ma⟩
  rw [test_iff h j,off_agree i left,off_agree i right]
  exact (test_iff h j c i).mp ok

theorem repair_inside (h : Legal G) (p : plain G) (a : BranchCap G c)
    (u : Joint G c) (t : Interior G e) : ∃ b : C,
    ∀ f v w, joins G f v w → Touch G e f v w → ∀ i, testEdge G (colourAt c e b) f v w i := by
  obtain ⟨x,y,j,dx,dy⟩ := t
  obtain ⟨f,v,r⟩ := port_exists p h j.1 dx j.2.2.2.1
  obtain ⟨g,w,s⟩ := port_exists p h j.2.1 dy j.2.2.2.2
  obtain ⟨b,lb,rb⟩ := choose_inside h p u j r s
  have half : ∀ k l z, joins G k l z → k ≠ e → e ∈ (G.atV l).edges →
      ∀ i, testEdge G (colourAt c e b) k l z i := by
    intro k l z m ne el i
    rcases ends h j m.1 el with rfl|rfl
    · obtain ⟨rfl,rfl⟩ := port_unique p h r (show Port G e l k z from ⟨dx,el,ne,m⟩)
      exact apply_choice h p a r lb i
    · obtain ⟨rfl,rfl⟩ := port_unique p h s (show Port G e l k z from ⟨dy,el,ne,m⟩)
      exact apply_choice h p a s rb i
  refine ⟨b,?_⟩
  rintro k l z m ⟨ne,el|ez⟩ i
  · exact half _ _ _ m ne el i
  · exact reverse_test (half _ _ _ (flip_join m) ne ez i)

theorem fill (h : Legal G) (p : plain G) (L : List α)
    (a : BranchCap G c) (u : Joint G c) (q : Pending G c L) :
    ∃ c', Good G c' ∧ ∀ v ∈ G.vs, (G.atV v).d ≠ 2 →
      ∀ f ∈ (G.atV v).edges, c' f = c f := by
  induction L generalizing c with
  | nil =>
    exact ⟨c,⟨fun v m d i => (a v m i).1 d,fun f v w j i => q f v w j (by simp) i⟩,
      fun _ _ _ _ _ => rfl⟩
  | cons e L ih =>
    by_cases t : Interior G e
    · obtain ⟨b,r⟩ := repair_inside h p a u t
      have z : Pending G (colourAt c e b) L := by
        intro f v w j none i
        by_cases hit : Touch G e f v w
        · exact r f v w j hit i
        · apply untouched h j b i hit
          apply q f v w j _ i
          intro g mg tg
          rcases List.mem_cons.mp mg with rfl|m
          · exact hit
          · exact none g m tg
      obtain ⟨x,y,j,dx,dy⟩ := t
      obtain ⟨a',u'⟩ := stable_update h j dx dy b a u
      obtain ⟨c',w,fixed⟩ := ih a' u' z
      exact ⟨c',w,fun v m d f mf =>
        (fixed v m d f mf).trans (updated (c := c) h j dx dy b m d f mf)⟩
    · apply ih a u
      intro f v w j none i
      apply q f v w j _ i
      intro g mg tg
      rcases List.mem_cons.mp mg with rfl|m
      · contradiction
      · exact none g m tg

theorem extend_boundary (h : Legal G) (p : plain G) (r : Boundary G c) :
    ∃ c', Good G c' ∧ ∀ v ∈ G.vs, (G.atV v).d ≠ 2 →
      ∀ f ∈ (G.atV v).edges, c' f = c f := by
  apply fill h p (G.vs.flatMap fun v => (G.atV v).edges) r.1 r.2.1
  intro f v w j none
  apply r.2.2 f v w j
  intro e t
  obtain ⟨x,y,a,_⟩ := t
  exact none e (List.mem_flatMap.mpr ⟨x,a.1,a.2.2.2.1⟩) (by exact ⟨x,y,a,by assumption⟩)

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x y v w : V} {e f g : α} {c : α → C}

/-- Ends of an actual three-edge thread. The two outer vertices can agree. -/
structure Three (G : Net V α) (e : α) (x y : V) (f : α) (v : V) (g : α) (w : V) : Prop where
  middle : joins G e x y
  left : Port G e x f v
  right : Port G e y g w
  branchL : (G.atV v).d ≠ 2
  branchR : (G.atV w).d ≠ 2

def Missing (G : Net V α) (c : α → C) (v : V) (m : C) :=
  hits c (G.atV v).edges m = 0

def MatchEnds (G : Net V α) (c : α → C) :=
  ∀ e x y f v g w, Three G e x y f v g w →
    c f ≠ c g ∧ ((G.atV v).d = 3 → (G.atV w).d = 3 →
      ∃ m n, Missing G c v m ∧ Missing G c w n ∧ fits (c f) m (c g) n = true)

def Short (G : Net V α) (c : α → C) :=
  ∀ e x f v w, Port G e x f v → joins G e x w →
    (G.atV v).d ≠ 2 → (G.atV w).d ≠ 2 →
    ∀ i, 2 * (bit (c e == i) + off G c v f i) ≤ (G.atV v).d

def Direct (G : Net V α) (c : α → C) :=
  ∀ f v w, joins G f v w → (G.atV v).d ≠ 2 → (G.atV w).d ≠ 2 →
    ∀ i, testEdge G c f v w i

structure Frame (G : Net V α) (c : α → C) : Prop where
  cap : BranchCap G c
  direct : Direct G c
  cherry : Short G c
  three : MatchEnds G c

theorem spare (h : Legal G) (a : BranchCap G c) (dv : (G.atV v).d = 3)
    (j : joins G f x v) {m i : C} (u : Missing G c v m) (t : i = c f ∨ i = m) :
    off G c v f i = 0 := by
  have q := hits_decomp h j.2.1 j.2.2.2.2 c i
  rcases t with r|r
  · subst i
    have d := (a v j.2.1 (c f)).1 dv
    rw [show bit (c f == c f) = 1 by simp [bit]] at q
    omega
  · subst i
    unfold Missing at u
    omega

theorem joint_of_frame (h : Legal G) (a : Frame G c) : Joint G c := by
  intro e x y j f v g w r s l d
  have t : Three G e x y f v g w := ⟨j,r,s,by omega,by omega⟩
  obtain ⟨m,n,mm,mn,q⟩ := (a.three _ _ _ _ _ _ _ t).2 l d
  obtain ⟨i,u,z⟩ := ((thread _ _ _ _).mp q).2
  exact ⟨i,spare h a.cap l r.2.2.2 mm u,spare h a.cap d s.2.2.2 mn z⟩

def Clear (G : Net V α) (f : α) (x y : V) :=
  ∀ e, Interior G e → ¬ Touch G e f x y

theorem clear_other (r : Port G f x e v) (q : Clear G f x y) :
    (G.atV v).d ≠ 2 := by
  intro d
  have j := r.2.2.2
  exact q e ⟨x,v,j,r.1,d⟩ ⟨Ne.symm r.2.2.1,Or.inl j.2.2.2.1⟩

theorem reverse_clear (q : Clear G f x y) : Clear G f y x := by
  rintro e t ⟨ne,a⟩
  exact q e t ⟨ne,a.symm⟩

theorem terminal_ok (p : plain G) (h : Legal G) (s : Short G c)
    (j : joins G f x y) (dx : (G.atV x).d = 2) (dy : (G.atV y).d ≠ 2)
    (q : Clear G f x y) (i : C) : testEdge G c f x y i := by
  obtain ⟨e,v,r⟩ := port_exists p h j.1 dx j.2.2.2.1
  have l : Port G e x f y := ⟨dx,r.2.2.2.2.2.2.1,Ne.symm r.2.2.1,j⟩
  exact (port_test p h l c i).mpr (s e x f y v l r.2.2.2 dy (clear_other r q) i)

theorem port_count (p : plain G) (h : Legal G) (r : Port G e x f v)
    (c : α → C) (i : C) : off G c x e i = bit (c f == i) := by
  have j := r.2.2.2
  have z : ((eraseEdge G e).atV x).edges = [f] := by
    apply one_list _ (erase_mem.mpr ⟨j.2.2.2.1,r.2.2.1⟩)
    have t := lower h p j.1 r.2.1
    rw [r.1] at t
    simpa [Cell.d,eraseEdge] using t
  unfold off
  rw [z,hits_filter,tally_cons]; rfl

theorem middle_ok (p : plain G) (h : Legal G) (a : MatchEnds G c)
    (j : joins G e x y) (dx : (G.atV x).d = 2) (dy : (G.atV y).d = 2)
    (q : Clear G e x y) (i : C) : testEdge G c e x y i := by
  obtain ⟨f,v,r⟩ := port_exists p h j.1 dx j.2.2.2.1
  obtain ⟨g,w,s⟩ := port_exists p h j.2.1 dy j.2.2.2.2
  have ne := (a e x y f v g w ⟨j,r,s,clear_other r q,clear_other s (reverse_clear q)⟩).1
  rw [test_iff h j,dx,dy,port_count p h r,port_count p h s]
  unfold bit
  split <;> split <;> simp_all

theorem frame_boundary (p : plain G) (h : Legal G) (a : Frame G c) : Boundary G c := by
  refine ⟨a.cap,joint_of_frame h a,?_⟩
  intro e x y j q i
  by_cases dx : (G.atV x).d = 2
  · by_cases dy : (G.atV y).d = 2
    · exact middle_ok p h a.three j dx dy q i
    · exact terminal_ok p h a.cherry j dx dy q i
  · by_cases dy : (G.atV y).d = 2
    · exact reverse_test (terminal_ok p h a.cherry (flip_join j) dy dx (reverse_clear q) i)
    · exact a.direct e x y j dx dy i

def FrameGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (G : Net V α), Legal G → plain G → TwoCubic G → (¬ ∃ e x y, Pendant G e x y) →
    ∃ c, Frame G c

theorem of_frame (core : FrameGoal) : Conjecture14 := by
  apply of_cubicCore
  intro V α _ _ _ _ G h p t d
  obtain ⟨c,a⟩ := core V α G h p t d
  obtain ⟨c',w,_⟩ := extend_boundary h p (frame_boundary p h a)
  exact ⟨c',w⟩

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq α]

/-- At most two distinct edge labels can use any single vertex. -/
def DegreeTwo (A : α → Prop) (R : α → V → Prop) :=
  ∀ x e f g, A e → A f → A g → R e x → R f x → R g x →
    e = f ∨ e = g ∨ f = g

def Heads (A : α → Prop) (R : α → V → Prop) (pick : α → V) :=
  (∀ a, A a → R a (pick a)) ∧ ∀ a b, A a → A b → pick a = pick b → a = b

theorem filter_shorter (L : List α) (a : α) (ha : a ∈ L) :
    (L.filter (fun b => decide (b ≠ a))).length < L.length := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · rename_i h
      have ne := of_decide_eq_true h
      have m := (List.mem_cons.mp ha).resolve_left (Ne.symm ne)
      rw [List.length_cons]; exact Nat.succ_lt_succ (ih m)
    · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem reserve (m : Nat) (L : List α) (size : L.length ≤ m)
    (A : α → Prop) (R : α → V → Prop) (cover : ∀ a, A a → a ∈ L)
    (pair : ∀ a, A a → ∃ x y, x ≠ y ∧ R a x ∧ R a y)
    (two : DegreeTwo A R) (z : V)
    (alone : ∀ a b, A a → A b → R a z → R b z → a = b) :
    ∃ pick, Heads A R pick ∧ ∀ a, A a → pick a ≠ z := by
  induction m generalizing L A z with
  | zero =>
    have empty : ∀ a, ¬ A a := by
      intro a ha
      have := List.length_pos_of_mem (cover a ha)
      omega
    exact ⟨fun _ => z,⟨fun a ha => (empty a ha).elim,
      fun a _ ha => (empty a ha).elim⟩,fun a ha => (empty a ha).elim⟩
  | succ m ih =>
    by_cases nonempty : ∃ a, A a
    · have choice : ∃ e, A e ∧ ∀ a, A a → R a z → a = e := by
        by_cases hit : ∃ e, A e ∧ R e z
        · obtain ⟨e,he,r⟩ := hit
          exact ⟨e,he,fun a ha t => alone a e ha he t r⟩
        · obtain ⟨e,he⟩ := nonempty
          exact ⟨e,he,fun a ha t => (hit ⟨a,ha,t⟩).elim⟩
      obtain ⟨e,he,special⟩ := choice
      have next : ∃ y, R e y ∧ y ≠ z := by
        obtain ⟨x,y,n,u,v⟩ := pair e he
        by_cases h : x = z
        · subst x; exact ⟨y,v,Ne.symm n⟩
        · exact ⟨x,u,h⟩
      obtain ⟨y,ry,ny⟩ := next
      let B := fun a => A a ∧ a ≠ e
      let T := L.filter (fun a => decide (a ≠ e))
      have shorter : T.length ≤ m := by
        have u : T.length < L.length := filter_shorter L e (cover e he)
        omega
      have ct : ∀ a, B a → a ∈ T := fun a ha =>
        List.mem_filter.mpr ⟨cover a ha.1,decide_eq_true ha.2⟩
      have dt : DegreeTwo B R := fun x a b c ha hb hc => two x a b c ha.1 hb.1 hc.1
      have single : ∀ a b, B a → B b → R a y → R b y → a = b := by
        intro a b ha hb ra rb
        exact ((two y a b e ha.1 hb.1 he ra rb ry).resolve_right
          (fun r => r.elim ha.2 hb.2))
      obtain ⟨pick,⟨valid,inj⟩,avoid⟩ := ih T shorter B ct (fun a ha => pair a ha.1) dt y single
      refine ⟨fun a => if a = e then y else pick a,⟨?_,?_⟩,?_⟩
      · intro a ha
        dsimp only
        split
        · subst a; exact ry
        · exact valid a ⟨ha,by assumption⟩
      · intro a b ha hb eq
        dsimp only at eq
        by_cases ae : a = e <;> by_cases be : b = e
        · exact ae.trans be.symm
        · rw [if_pos ae,if_neg be] at eq
          exact (avoid b ⟨hb,be⟩ eq.symm).elim
        · rw [if_neg ae,if_pos be] at eq
          exact (avoid a ⟨ha,ae⟩ eq).elim
        · rw [if_neg ae,if_neg be] at eq
          exact inj a b ⟨ha,ae⟩ ⟨hb,be⟩ eq
      · intro a ha
        dsimp only
        split
        · exact ny
        · rename_i ne
          intro r
          have u := valid a ⟨ha,ne⟩
          rw [r] at u
          exact ne (special a ha u)
    · have empty : ∀ a, ¬ A a := fun a ha => nonempty ⟨a,ha⟩
      exact ⟨fun _ => z,⟨fun a ha => (empty a ha).elim,
        fun a _ ha => (empty a ha).elim⟩,fun a ha => (empty a ha).elim⟩

theorem orient (L : List α) (A : α → Prop) (R : α → V → Prop)
    (cover : ∀ a, A a → a ∈ L)
    (pair : ∀ a, A a → ∃ x y, x ≠ y ∧ R a x ∧ R a y)
    (two : DegreeTwo A R) :
    ∃ pick : α → Option V, (∀ a, A a → ∃ x, pick a = some x ∧ R a x) ∧
    ∀ a b, A a → A b → pick a = pick b → a = b := by
  let S := fun a (v : Option V) => ∃ x, v = some x ∧ R a x
  have ps : ∀ a, A a → ∃ x y, x ≠ y ∧ S a x ∧ S a y := by
    intro a ha
    obtain ⟨x,y,q,u,v⟩ := pair a ha
    exact ⟨some x,some y,fun h => q (Option.some.inj h),⟨x,rfl,u⟩,y,rfl,v⟩
  have ts : DegreeTwo A S := by
    rintro _ a b c ha hb hc ⟨x,rfl,t⟩ ⟨y,u,m⟩ ⟨z,v,n⟩
    cases u; cases v; exact two x a b c ha hb hc t m n
  obtain ⟨pick,w,_⟩ := reserve L.length L (Nat.le_refl _) A S cover ps ts none
    (by rintro _ _ _ _ ⟨_,h,_⟩; contradiction)
  exact ⟨pick,w⟩

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x y v w : V} {e f g : α} {c : α → C}

def Link (G : Net V α) (e f : α) (v : V) (g : α) (w : V) :=
  v ≠ w ∧ (G.atV v).d = 3 ∧ (G.atV w).d = 3 ∧
  ∃ x y, Three G e x y f v g w

def Late (G : Net V α) (v : V) :=
  (G.atV v).d = 3 ∧ ∀ f ∈ (G.atV v).edges, ∃ e g w, Link G e f v g w

def Active (G : Net V α) (e : α) :=
  ∃ f v g w, Link G e f v g w ∧ ¬ Late G v ∧ ¬ Late G w

def Eligible (G : Net V α) (e : α) (v : V) :=
  ∃ f g w, Link G e f v g w

theorem rev_three (t : Three G e x y f v g w) : Three G e y x g w f v :=
  ⟨flip_join t.middle,t.right,t.left,t.branchR,t.branchL⟩

theorem rev_link (r : Link G e f v g w) : Link G e g w f v := by
  obtain ⟨n,d,b,x,y,t⟩ := r
  exact ⟨Ne.symm n,b,d,y,x,rev_three t⟩

theorem rev_port (r : Port G e x f v) (j : joins G e x y) : Port G f x e y :=
  ⟨r.1,r.2.2.2.2.2.2.1,Ne.symm r.2.2.1,j⟩

theorem from_terminal (p : plain G) (h : Legal G)
    {a b s z : V} {k l : α} (t : Three G e x y f v g w)
    (u : Three G k a b f s l z) :
    v = s ∧ e = k ∧ g = l ∧ w = z := by
  have n := t.branchL
  have d := u.left.1
  have r := t.left.2.2.2
  have q := u.left.2.2.2
  have eq : v = s := by
    rcases ends h q r.2.1 r.2.2.2.2 with m|m
    · subst v; contradiction
    · exact m
  subst s
  have xa := h.unique _ _ _ _ (flip_join r) (flip_join q)
  subst a
  obtain ⟨rfl,rfl⟩ := port_unique p h (rev_port t.left t.middle) (rev_port u.left u.middle)
  obtain ⟨rfl,rfl⟩ := port_unique p h t.right u.right
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem from_middle (p : plain G) (h : Legal G) (r : Link G e f v g w)
    {a b : α} {s z : V} (u : Link G e a s b z) :
    (f = a ∧ v = s ∧ g = b ∧ w = z) ∨ (f = b ∧ v = z ∧ g = a ∧ w = s) := by
  obtain ⟨_,_,_,x,y,t⟩ := r
  obtain ⟨_,_,_,l,m,q⟩ := u
  rcases ends h t.middle q.middle.1 q.middle.2.2.2.1 with k|k
  · subst l
    have d := h.unique _ _ _ _ t.middle q.middle
    subst m
    obtain ⟨a1,a2⟩ := port_unique p h t.left q.left
    obtain ⟨b1,b2⟩ := port_unique p h t.right q.right
    exact Or.inl ⟨a1,a2,b1,b2⟩
  · subst l
    have d := h.unique _ _ _ _ (flip_join t.middle) q.middle
    subst m
    obtain ⟨a1,a2⟩ := port_unique p h t.left q.right
    obtain ⟨b1,b2⟩ := port_unique p h t.right q.left
    exact Or.inr ⟨a1,a2,b1,b2⟩

theorem link_once (p : plain G) (h : Legal G)
    {a b : α} {s z : V} (r : Link G e f v g w) (u : Link G a f s b z) :
    v = s ∧ e = a ∧ g = b ∧ w = z := by
  obtain ⟨_,_,_,_,_,t⟩ := r
  obtain ⟨_,_,_,_,_,q⟩ := u
  exact from_terminal p h t q

theorem link_mem (r : Link G e f v g w) : f ∈ (G.atV v).edges ∧ v ∈ G.vs := by
  obtain ⟨_,_,_,_,_,t⟩ := r
  exact ⟨t.left.2.2.2.2.2.2.2,t.left.2.2.2.2.1⟩

theorem not_late (p : plain G) (h : Legal G) (a : Active G e) (u : Eligible G e v) :
    ¬ Late G v := by
  obtain ⟨f,x,g,y,r,nx,ny⟩ := a
  obtain ⟨i,j,z,b⟩ := u
  rcases from_middle p h r b with ⟨_,rfl,_,_⟩|⟨_,_,_,rfl⟩ <;> assumption

theorem list_three {L : List α} (d : L.length = 3) : ∃ a b c, L = [a,b,c] := by
  match L with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at d

theorem full_three {L : List α} {a b d : α} (u : L.length = 3)
    (ma : a ∈ L) (mb : b ∈ L) (md : d ∈ L) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    ∀ z ∈ L, z = a ∨ z = b ∨ z = d := by
  obtain ⟨r,s,t,rfl⟩ := list_three u
  intro z mz
  simp at ma mb md mz
  rcases ma with rfl|rfl|rfl <;> rcases mb with rfl|rfl|rfl <;>
    rcases md with rfl|rfl|rfl <;> rcases mz with rfl|rfl|rfl <;> simp_all

theorem link_degree (p : plain G) (h : Legal G) : DegreeTwo (Active G) (Eligible G) := by
  intro v a b d ha _ _ ra rb rd
  have n := not_late p h ha ra
  obtain ⟨f,g,w,r⟩ := ra
  obtain ⟨i,j,u,s⟩ := rb
  obtain ⟨k,l,z,t⟩ := rd
  by_cases fi : f = i
  · subst i; exact Or.inl (link_once p h r s).2.1
  by_cases fk : f = k
  · subst k; exact Or.inr (Or.inl (link_once p h r t).2.1)
  by_cases ik : i = k
  · subst k; exact Or.inr (Or.inr (link_once p h s t).2.1)
  apply False.elim
  apply n
  refine ⟨r.2.1,?_⟩
  have len : (G.atV v).edges.length = 3 := by simpa [Cell.d,p v] using r.2.1
  intro q m
  rcases full_three len (link_mem r).1 (link_mem s).1 (link_mem t).1 fi fk ik q m with rfl|rfl|rfl
  · exact ⟨_,_,_,r⟩
  · exact ⟨_,_,_,s⟩
  · exact ⟨_,_,_,t⟩

def Oriented (G : Net V α) (pick : α → Option V) :=
  (∀ e, Active G e → ∃ x, pick e = some x ∧ Eligible G e x) ∧
  ∀ a b, Active G a → Active G b → pick a = pick b → a = b

theorem orient_links (p : plain G) (h : Legal G) : ∃ pick, Oriented G pick := by
  apply orient (G.vs.flatMap fun x => (G.atV x).edges) _ _ _ _ (link_degree p h)
  · rintro e ⟨f,v,g,w,⟨_,_,_,x,y,t⟩,_⟩
    exact List.mem_flatMap.mpr ⟨x,t.middle.1,t.middle.2.2.2.1⟩
  · rintro e ⟨f,v,g,w,r,_⟩
    exact ⟨v,w,r.1,⟨f,g,w,r⟩,g,f,v,rev_link r⟩

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x y v w : V} {e f g : α} {c b : α → C} {A : V → Prop}

def Compatible (G : Net V α) (c : α → C) (f : α) (v : V) (g : α) (w : V) :=
  c f ≠ c g ∧ ((G.atV v).d = 3 → (G.atV w).d = 3 →
    ∃ m n, Missing G c v m ∧ Missing G c w n ∧ fits (c f) m (c g) n = true)

theorem fits_rev {a m d n : C} (q : fits a m d n = true) : fits d n a m = true := by
  obtain ⟨r,i,s,t⟩ := (thread ..).mp q
  exact (thread ..).mpr ⟨Ne.symm r,i,t,s⟩

theorem swap_ends (u : Compatible G c f v g w) : Compatible G c g w f v := by
  refine ⟨Ne.symm u.1,fun dw dv => ?_⟩
  obtain ⟨m,n,r,s,t⟩ := u.2 dv dw
  exact ⟨n,m,s,r,fits_rev t⟩

structure Unfilled (G : Net V α) (c : α → C) (A : V → Prop) : Prop where
  cap : ∀ v ∈ G.vs, ¬ A v → ∀ i, ((G.atV v).d = 3 → hits c (G.atV v).edges i ≤ 1) ∧
                   ((G.atV v).d = 4 → hits c (G.atV v).edges i ≤ 2)
  direct : Direct G c
  cherry : Short G c
  three : ∀ e x y f v g w, Three G e x y f v g w → ¬ A v → ¬ A w → Compatible G c f v g w

def Same (G : Net V α) (b c : α → C) (v : V) :=
  ∀ a ∈ (G.atV v).edges, b a = c a

theorem star_hits (s : Same G b c v) (i : C) :
    hits b (G.atV v).edges i = hits c (G.atV v).edges i := by
  unfold hits
  rw [List.map_inj_left.mpr s]

theorem same_pair (t : Three G e x y f v g w) (s : Same G b c v) (r : Same G b c w)
    (a : Compatible G c f v g w) : Compatible G b f v g w := by
  unfold Compatible Missing at *
  simp only [s f t.left.2.2.2.2.2.2.2,r g t.right.2.2.2.2.2.2.2,star_hits s,star_hits r]
  exact a

theorem late_other (h : Legal G) (l : Late G v) (j : joins G f v w) : (G.atV w).d = 2 := by
  obtain ⟨_,_,_,_,_,_,x,_,t⟩ := l.2 f j.2.2.2.1
  rw [h.unique _ _ _ _ j (flip_join t.left.2.2.2)]
  exact t.left.1

theorem early_short (p : plain G) (h : Legal G) (r : Port G e x f v)
    (j : joins G e x w) (n : (G.atV w).d ≠ 2) : ¬ Late G v := by
  intro l
  obtain ⟨_,_,_,_,_,_,a,_,t⟩ := l.2 f r.2.2.2.2.2.2.2
  have eq := h.unique _ _ _ _ (flip_join r.2.2.2) (flip_join t.left.2.2.2)
  subst a
  obtain ⟨_,q⟩ := port_unique p h (rev_port r j) (rev_port t.left t.middle)
  exact n (q.symm ▸ t.right.1)

theorem other_same (h : Legal G) (l : Late G v)
    (keep : ∀ a, a ∉ (G.atV v).edges → b a = c a)
    (mw : w ∈ G.vs) (nw : (G.atV w).d ≠ 2) (ne : w ≠ v) : Same G b c w := by
  intro a ma
  apply keep
  intro av
  obtain ⟨e,g,z,u⟩ := l.2 a av
  exact nw (late_other h l (show joins G a v w from ⟨(link_mem u).2,mw,Ne.symm ne,av,ma⟩))

theorem absent (p : plain G) (d : (G.atV w).d = 3) (a : g ∈ (G.atV w).edges)
    (c : α → C) : ∃ n, c g ≠ n ∧ Missing G c w n := by
  obtain ⟨n,k⟩ := fresh ((G.atV w).edges.map c) (by simpa [Cell.d,p w] using d)
  exact ⟨n,fun eq => k (List.mem_map.mpr ⟨g,a,eq⟩),not_hit k⟩

def Demand (G : Net V α) (A : V → Prop) (c : α → C) (f : α) (v : V) (t m : C) :=
  t ≠ m ∧ ∀ e g w, Link G e f v g w → ¬ A w → c g = t ∧ Missing G c w m

theorem demand_exists (p : plain G) (h : Legal G) (l : Late G v)
    (a : f ∈ (G.atV v).edges) (A : V → Prop) (c : α → C) : ∃ t m, Demand G A c f v t m := by
  obtain ⟨e,g,w,r⟩ := l.2 f a
  obtain ⟨m,n,k⟩ := absent p r.2.2.1 (link_mem (rev_link r)).1 c
  refine ⟨c g,m,n,?_⟩
  intro i j z s _
  obtain ⟨_,_,rfl,rfl⟩ := link_once p h r s
  exact ⟨rfl,k⟩

theorem labels_three (h : Legal G) (mv : v ∈ G.vs) {a d k : α}
    (eq : (G.atV v).edges = [a,d,k]) : a ≠ d ∧ a ≠ k ∧ d ≠ k := by
  have r := h.once v mv
  rw [eq] at r
  have u := r a (by simp)
  have z := r d (by simp)
  simp only [tally_cons,show ∀ p : α → Bool, tally [] p = 0 from fun _ => rfl] at u z
  refine ⟨?_,?_,?_⟩ <;> intro t <;> subst_vars <;> simp [bit] at u z <;> omega

theorem small_star : ∀ a d k : C, a ≠ d → a ≠ k → d ≠ k → ∀ i, count [a,d,k] i ≤ 1 := by decide

structure Patch (G : Net V α) (A : V → Prop) (c b : α → C) (v : V) : Prop where
  keep : ∀ a, a ∉ (G.atV v).edges → b a = c a
  cap : ∀ i, hits b (G.atV v).edges i ≤ 1
  links : ∀ e f g w, Link G e f v g w → ¬ A w → Compatible G b f v g w

theorem patch_exists (p : plain G) (h : Legal G) (mv : v ∈ G.vs) (l : Late G v)
    (A : V → Prop) (c : α → C) : ∃ b, Patch G A c b v := by
  obtain ⟨a,d,k,eq⟩ := list_three (show (G.atV v).edges.length = 3 by simpa [Cell.d,p v] using l.1)
  obtain ⟨ad,ak,dk⟩ := labels_three h mv eq
  obtain ⟨t,m,ta⟩ := demand_exists p h l (f:=a) (by simp [eq]) A c
  obtain ⟨u,n,ud⟩ := demand_exists p h l (f:=d) (by simp [eq]) A c
  obtain ⟨s,o,sk⟩ := demand_exists p h l (f:=k) (by simp [eq]) A c
  obtain ⟨i,j,r,y,iy,ij,ir,yj,yr,jr,fi,fj,fr⟩ := star_witness t m u n s o ta.1 ud.1 sk.1
  let b := fun f => if f = a then i else if f = d then j else if f = k then r else c f
  have keep : ∀ f, f ∉ (G.atV v).edges → b f = c f := by
    intro f q
    simp [eq] at q
    simp [b,q.1,q.2.1,q.2.2]
  have ba : b a = i := by simp [b]
  have bd : b d = j := by simp [b,Ne.symm ad]
  have bk : b k = r := by simp [b,Ne.symm ak,Ne.symm dk]
  have map : (G.atV v).edges.map b = [i,j,r] := by simp [eq,ba,bd,bk]
  have my : Missing G b v y := by
    unfold Missing hits
    rw [map]
    apply not_hit
    simp [Ne.symm iy,yj,yr]
  refine ⟨b,keep,fun z => ?_,?_⟩
  · unfold hits
    rw [map]
    exact small_star i j r ij ir jr z
  intro e f g w q nw
  have same := other_same h l keep (link_mem (rev_link q)).2 (by rw [q.2.2.1]; decide) (Ne.symm q.1)
  have helper : ∀ t m, Demand G A c f v t m → fits t m (b f) y = true → Compatible G b f v g w := by
    intro z x dem ft
    obtain ⟨cg,mg⟩ := dem.2 e g w q nw
    have bg := (same g (link_mem (rev_link q)).1).trans cg
    rw [← bg] at ft
    refine ⟨Ne.symm ((thread ..).mp ft).1,fun _ _ => ⟨y,x,my,?_,fits_rev ft⟩⟩
    unfold Missing
    rw [star_hits same]
    exact mg
  have mf := (link_mem q).1
  simp [eq] at mf
  rcases mf with rfl|rfl|rfl
  · exact helper _ _ ta (by rw [ba]; exact fi)
  · exact helper _ _ ud (by rw [bd]; exact fj)
  · exact helper _ _ sk (by rw [bk]; exact fr)

theorem late_link (p : plain G) (h : Legal G) (l : Late G v)
    (t : Three G e x y f v g w) : Link G e f v g w := by
  obtain ⟨i,j,z,r⟩ := l.2 f t.left.2.2.2.2.2.2.2
  obtain ⟨_,_,s⟩ := r.2.2.2
  obtain ⟨_,rfl,rfl,rfl⟩ := from_terminal p h t s
  exact r

theorem patch_step (p : plain G) (h : Legal G) (l : Late G v) (a : Unfilled G c A)
    (q : Patch G A c b v) : Unfilled G b (fun w => A w ∧ w ≠ v) := by
  have keep {w : V} := other_same (w:=w) h l q.keep
  have ep : ∀ w, ¬ (A w ∧ w ≠ v) → w ≠ v → ¬ A w := fun _ n d r => n ⟨r,d⟩
  constructor
  · intro w mw n i
    by_cases wv : w = v
    · subst w
      exact ⟨fun _ => q.cap i,fun d => False.elim (by have := l.1; omega)⟩
    by_cases d : (G.atV w).d = 2
    · simp [d]
    rw [star_hits (keep mw d wv)]
    exact a.cap w mw (ep w n wv) i
  · intro f u w j du dw i
    have su := keep j.1 du (by intro eq; subst u; exact dw (late_other h l j))
    have sw := keep j.2.1 dw (by intro eq; subst w; exact du (late_other h l (flip_join j)))
    rw [test_iff h j,off_agree i (fun r m _ => su r m),off_agree i (fun r m _ => sw r m)]
    exact (test_iff h j c i).mp (a.direct f u w j du dw i)
  · intro e x f u w r j du dw i
    have su := keep r.2.2.2.2.1 du (by intro eq; subst u; exact early_short p h r j dw l)
    have sw := keep j.2.1 dw (by intro eq; subst w; exact early_short p h (rev_port r j) r.2.2.2 du l)
    rw [sw e j.2.2.2.2,off_agree i (fun z m _ => su z m)]
    exact a.cherry e x f u w r j du dw i
  · intro e x y f u g w t nu nw
    by_cases uv : u = v
    · subst u
      have r := late_link p h l t
      exact q.links e f g w r (ep w nw (Ne.symm r.1))
    by_cases wv : w = v
    · subst w
      exact swap_ends (q.links e g f u (late_link p h l (rev_three t)) (ep u nu uv))
    exact same_pair t (keep t.left.2.2.2.2.1 t.branchL uv) (keep t.right.2.2.2.2.1 t.branchR wv)
      (a.three e x y f u g w t (ep u nu uv) (ep w nw wv))

theorem restore_all (p : plain G) (h : Legal G) (L : List V) (a : Unfilled G c A)
    (cover : ∀ v, A v → v ∈ L) (sub : ∀ v, A v → v ∈ G.vs ∧ Late G v) :
    ∃ b, Frame G b := by
  induction L generalizing A c with
  | nil =>
    have n : ∀ v, ¬ A v := fun v d => by have := cover v d; contradiction
    exact ⟨c,fun v m => a.cap v m (n v),a.direct,a.cherry,
      fun e x y f v g w t => a.three e x y f v g w t (n v) (n w)⟩
  | cons v L ih =>
    by_cases av : A v
    · obtain ⟨mv,l⟩ := sub v av
      obtain ⟨b,q⟩ := patch_exists p h mv l A c
      exact ih (patch_step p h l a q)
        (fun w n => (List.mem_cons.mp (cover w n.1)).resolve_left n.2) (fun w n => sub w n.1)
    exact ih a (fun w n => (List.mem_cons.mp (cover w n)).resolve_left (by intro e; subst w; contradiction)) sub

end Majority.Split


namespace Majority.Split
variable {α V : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x y v w : V} {e f g : α} {c b : α → C} {pick : α → Option V}

def Head (G : Net V α) (pick : α → Option V) (f : α) (v : V) :=
  ∃ e g w, Active G e ∧ Link G e f v g w ∧ pick e = some v

structure Selection (G : Net V α) (S : α → V → Prop) : Prop where
  allowed : ∀ f v, S f v → ∃ e g w, Active G e ∧ Link G e f v g w
  unique : ∀ f g v, S f v → S g v → f = g

theorem selected (p : plain G) (h : Legal G) (o : Oriented G pick) :
    Selection G (Head G pick) := by
  constructor
  · rintro f v ⟨e,g,w,a,r,_⟩
    exact ⟨e,g,w,a,r⟩
  · rintro f g v ⟨e,i,x,a,r,u⟩ ⟨d,j,y,k,s,t⟩
    have eq := o.2 e d a k (u.trans t.symm)
    subst d
    rcases from_middle p h r s with q|q
    · exact q.1
    exact False.elim (s.1 q.2.1)

theorem one_head (p : plain G) (h : Legal G) (o : Oriented G pick)
    (a : Active G e) (r : Link G e f v g w) :
    (Head G pick f v ∧ ¬ Head G pick g w) ∨ (Head G pick g w ∧ ¬ Head G pick f v) := by
  obtain ⟨z,k,i,j,u,s⟩ := o.1 e a
  have only : ∀ {d l : α} {q t : V}, Link G e d q l t → q ≠ z → ¬ Head G pick d q := by
    rintro d l q t m n ⟨b,_,_,_,x,y⟩
    have eq := (link_once p h m x).2.1
    subst b
    exact n (Option.some.inj (y.symm.trans k))
  rcases from_middle p h r s with q|q
  · have eq := q.2.1
    subst z
    exact Or.inl ⟨⟨e,g,w,a,r,k⟩,only (rev_link r) (Ne.symm r.1)⟩
  · have eq := q.2.2.2
    subst z
    exact Or.inr ⟨⟨e,f,v,a,rev_link r,k⟩,only r r.1⟩


structure Fixed (G : Net V α) (b : α → C) : Prop where
  cap : ∀ v ∈ G.vs, ¬ Late G v → ∀ i, ((G.atV v).d = 3 → hits b (G.atV v).edges i ≤ 1) ∧
                   ((G.atV v).d = 4 → hits b (G.atV v).edges i ≤ 2)
  direct : Direct G b
  cherry : Short G b
  mixed : ∀ e x y f v g w, Three G e x y f v g w →
    ((G.atV v).d ≠ 3 ∨ (G.atV w).d ≠ 3) → b f ≠ b g

structure Flexible (G : Net V α) (c : α → C) : Prop where
  equal : ∀ e f v g w, Active G e → Link G e f v g w → c f = c g
  adjust : ∀ S, Selection G S → ∃ b, Fixed G b ∧
    ∀ e f v g w, Active G e → Link G e f v g w →
      (S f v → Missing G b v (c f)) ∧ (¬ S f v → b f = c f)

theorem head_ok (p : plain G) (h : Legal G) (r : Link G e f v g w)
    (m : Missing G b v (b g)) : Compatible G b f v g w := by
  obtain ⟨i,_,mi⟩ := absent p r.2.2.1 (link_mem (rev_link r)).1 b
  have n : b f ≠ b g := by
    intro eq
    have d := hits_decomp h (link_mem r).2 (link_mem r).1 b (b g)
    rw [eq,show bit (b g == b g) = 1 by simp [bit]] at d
    unfold Missing at m
    omega
  exact ⟨n,fun _ _ => ⟨b g,i,m,mi,(thread ..).mpr ⟨n,b g,Or.inr rfl,Or.inl rfl⟩⟩⟩

theorem return_ok (p : plain G) (h : Legal G) (t : Three G e x y f v g v)
    (d : (G.atV v).d = 3) (a : ∀ i, hits b (G.atV v).edges i ≤ 1) :
    Compatible G b f v g v := by
  have j := t.left.2.2.2
  have q := t.right.2.2.2
  have ne : g ≠ f := by
    intro eq
    subst g
    exact t.middle.2.2.1 (h.unique _ _ _ _ (flip_join j) (flip_join q))
  have n : b f ≠ b g := by
    intro eq
    have z := hits_decomp h j.2.1 j.2.2.2.2 b (b g)
    rw [eq,show bit (b g == b g) = 1 by simp [bit]] at z
    have m : b g ∈ (((eraseEdge G f).atV v).edges.map b) :=
      List.mem_map.mpr ⟨g,erase_mem.mpr ⟨q.2.2.2.2,ne⟩,rfl⟩
    have u : 0 < off G b v f (b g) := tally_pos m
    have := a (b g)
    omega
  obtain ⟨i,_,mi⟩ := absent p d j.2.2.2.2 b
  exact ⟨n,fun _ _ => ⟨i,i,mi,mi,(thread ..).mpr ⟨n,i,Or.inr rfl,Or.inr rfl⟩⟩⟩

def OrientedSolution (G : Net V α) (pick : α → Option V) :=
  ∃ b, Fixed G b ∧ ∀ e f v g w, Active G e → Link G e f v g w →
    Head G pick f v → Missing G b v (b g)

theorem oriented_frame (p : plain G) (h : Legal G) (o : Oriented G pick)
    (u : OrientedSolution G pick) : ∃ b, Frame G b := by
  obtain ⟨b,k,r⟩ := u
  apply restore_all (c:=b) (A:=fun v => v ∈ G.vs ∧ Late G v) p h G.vs _
    (fun v n => n.1) (fun v n => n)
  refine ⟨fun v m n => k.cap v m (fun l => n ⟨m,l⟩),k.direct,k.cherry,?_⟩
  intro e x y f v g w t nv nw
  by_cases dv : (G.atV v).d = 3
  · by_cases dw : (G.atV w).d = 3
    · have mv := t.left.2.2.2.2.1
      have lv : ¬ Late G v := fun l => nv ⟨mv,l⟩
      have lw : ¬ Late G w := fun l => nw ⟨t.right.2.2.2.2.1,l⟩
      by_cases eq : v = w
      · subst w
        exact return_ok p h t dv (fun i => (k.cap v mv lv i).1 dv)
      have s : Link G e f v g w := ⟨eq,dv,dw,x,y,t⟩
      have a : Active G e := ⟨f,v,g,w,s,lv,lw⟩
      rcases one_head p h o a s with ⟨i,_⟩|⟨i,_⟩
      · exact head_ok p h s (r e f v g w a s i)
      · exact swap_ends (head_ok p h (rev_link s) (r e g w f v a (rev_link s) i))
    exact ⟨k.mixed e x y f v g w t (Or.inr dw),fun _ q => False.elim (dw q)⟩
  exact ⟨k.mixed e x y f v g w t (Or.inl dv),fun q => False.elim (dv q)⟩

theorem flexible_frame (p : plain G) (h : Legal G) (u : Flexible G c) :
    ∃ b, Frame G b := by
  obtain ⟨pick,o⟩ := orient_links p h
  obtain ⟨b,k,r⟩ := u.adjust _ (selected p h o)
  apply oriented_frame p h o
  refine ⟨b,k,?_⟩
  intro e f v g w a s i
  have j := ((one_head p h o a s).resolve_right (fun z => z.2 i)).2
  rw [(r e g w f v a (rev_link s)).2 j,← u.equal e f v g w a s]
  exact (r e f v g w a s).1 i

def OrientedGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (G : Net V α), Legal G → plain G → TwoCubic G → (¬ ∃ e x y, Pendant G e x y) →
    ∀ pick, Oriented G pick → OrientedSolution G pick

theorem of_oriented (core : OrientedGoal) : Conjecture14 := by
  apply of_frame
  intro V α _ _ _ _ G h p t d
  obtain ⟨pick,o⟩ := orient_links p h
  exact oriented_frame p h o (core V α G h p t d pick o)


def FlexibleGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (G : Net V α), Legal G → plain G → TwoCubic G → (¬ ∃ e x y, Pendant G e x y) →
    ∃ c, Flexible G c

theorem of_flexible (core : FlexibleGoal) : Conjecture14 := by
  apply of_frame
  intro V α _ _ _ _ G h p t d
  obtain ⟨c,u⟩ := core V α G h p t d
  exact flexible_frame p h u

end Majority.Split


namespace Majority.Chain
variable {V : Type} {R : V → V → Prop} {x y z : V}

inductive Reach (R : V → V → Prop) (x : V) : V → Prop
  | start : Reach R x x
  | step {u v} : Reach R x u → R u v → Reach R x v

def Tip (R : V → V → Prop) (x : V) := ∀ u v, R x u → R x v → u = v
def Thin (R : V → V → Prop) := ∀ x a b c, R x a → R x b → R x c →
    a = b ∨ a = c ∨ b = c

structure Segment (R : V → V → Prop) (x t : V) (S : V → Prop) : Prop where
  start : S x
  last : S t
  inner : ∀ a, S a → Tip R a → a = x ∨ a = t
  exit : ∀ a b, S a → R a b → ¬ S b → a = t
  prior : t ≠ x → ∃ a, S a ∧ R t a

theorem segment (sym : ∀ u v, R u v → R v u) (thin : Thin R)
    (first : Tip R x) (q : Reach R x y) : ∃ t S, Segment R x t S ∧ S y := by
  induction q with
  | start =>
    exact ⟨x,fun a => a = x,⟨rfl,rfl,fun _ e _ => Or.inl e,
      fun _ _ e _ _ => e,fun n => (n rfl).elim⟩,rfl⟩
  | @step u v _ uv ih =>
    obtain ⟨t,S,s,su⟩ := ih
    by_cases sv : S v
    · exact ⟨t,S,s,sv⟩
    have eq := s.exit u v su uv sv
    subst t
    have old : Tip R u → u = x := by
      intro h
      by_cases e : u = x
      · exact e
      obtain ⟨a,m,r⟩ := s.prior e
      exact False.elim (sv (h a v r uv ▸ m))
    refine ⟨v,fun a => S a ∨ a = v,⟨Or.inl s.start,Or.inr rfl,?_,?_,?_⟩,Or.inr rfl⟩
    · rintro a (m|e) h
      · rcases s.inner a m h with e|e
        · exact Or.inl e
        · subst a; exact Or.inl (old h)
      · exact Or.inr e
    · rintro a b (m|e) ab nb
      · have au := s.exit a b m ab (fun k => nb (Or.inl k))
        subst a
        by_cases ux : u = x
        · subst u; exact False.elim (nb (Or.inr (first b v ab uv)))
        obtain ⟨d,k,r⟩ := s.prior ux
        rcases thin u b v d ab uv r with i|i|i
        · exact False.elim (nb (Or.inr i))
        · exact False.elim (nb (Or.inl (i.symm ▸ k)))
        · exact False.elim (sv (i.symm ▸ k))
      · exact e
    · exact fun _ => ⟨u,Or.inl su,sym u v uv⟩

theorem no_third (sym : ∀ u v, R u v → R v u) (thin : Thin R)
    (tx : Tip R x) (ty : Tip R y) (tz : Tip R z) (ne : x ≠ y)
    (a : Reach R x y) (b : Reach R x z) : z = x ∨ z = y := by
  obtain ⟨t,S,s,m⟩ := segment sym thin tx a
  have eq := (s.inner y m ty).resolve_left (Ne.symm ne)
  subst t
  obtain ⟨d,k,r⟩ := s.prior (Ne.symm ne)
  have closed : ∀ v, Reach R x v → S v := by
    intro v h
    induction h with
    | start => exact s.start
    | @step u v _ uv hu =>
      by_cases n : S v
      · exact n
      have e := s.exit u v hu uv n
      subst u
      exact ty d v r uv ▸ k
  exact s.inner z (closed z b) tz


variable {E : Type} {I : E → V → Prop} {c : E → C} {a b : C}
def Proper (I : E → V → Prop) (c : E → C) :=
  ∀ v e f, I e v → I f v → c e = c f → e = f
def Free (I : E → V → Prop) (c : E → C) (x : V) (a : C) :=
  ∀ e, I e x → c e ≠ a
def PairwiseEnds (I : E → V → Prop) :=
  ∀ e x y z, I e x → I e y → I e z → x ≠ y → x ≠ z → y = z

def Touch (I : E → V → Prop) (c : E → C) (a b : C) (x y : V) :=
  x ≠ y ∧ ∃ e, I e x ∧ I e y ∧ (c e = a ∨ c e = b)

theorem symm_touch (x y : V) (r : Touch I c a b x y) : Touch I c a b y x := by
  obtain ⟨n,e,i,j,k⟩ := r
  exact ⟨Ne.symm n,e,j,i,k⟩

theorem thin_touch (p : Proper I c) (q : PairwiseEnds I) : Thin (Touch I c a b) := by
  rintro x u v w ⟨nu,e,i,j,h⟩ ⟨nv,f,k,l,s⟩ ⟨nw,g,m,n,t⟩
  have two : c e = c f ∨ c e = c g ∨ c f = c g := by
    rcases h with h|h <;> rcases s with s|s <;> rcases t with t|t <;> simp [h,s,t]
  rcases two with d|d|d
  · have := p x e f i k d
    subst f; exact Or.inl (q e x u v i j l nu nv)
  · have := p x e g i m d
    subst g; exact Or.inr (Or.inl (q e x u w i j n nu nw))
  · have := p x f g k m d
    subst g; exact Or.inr (Or.inr (q f x v w k l n nv nw))

theorem tip_touch (p : Proper I c) (q : PairwiseEnds I) (h : Free I c x a ∨ Free I c x b) :
    Tip (Touch I c a b) x := by
  rintro u v ⟨nu,e,i,j,s⟩ ⟨nv,f,k,l,t⟩
  have eq : c e = c f := by
    rcases h with m|m
    · exact (s.resolve_left (m e i)).trans (t.resolve_left (m f k)).symm
    · exact (s.resolve_right (m e i)).trans (t.resolve_right (m f k)).symm
  have := p x e f i k eq
  subst f
  exact q e x u v i j l nu nv

def exchange (a b i : C) := if i = a then b else if i = b then a else i

theorem invol : ∀ a b i : C, exchange a b (exchange a b i) = i := by decide

open scoped Classical
noncomputable def toggle (I : E → V → Prop) (c : E → C) (a b : C) (x : V) (e : E) : C := by
  exact if ∃ v, I e v ∧ Reach (Touch I c a b) x v then exchange a b (c e) else c e

theorem here {e : E} (m : I e y) (r : Reach (Touch I c a b) x y) :
    toggle I c a b x e = exchange a b (c e) := by
  exact if_pos ⟨y,m,r⟩

theorem away {e : E} (m : I e y) (r : ¬ Reach (Touch I c a b) x y) :
    toggle I c a b x e = c e := by
  unfold toggle
  split
  · rename_i h
    obtain ⟨z,k,s⟩ := h
    have ne : z ≠ y := by intro eq; subst z; contradiction
    have n : ¬ (c e = a ∨ c e = b) := fun q => r (.step s ⟨ne,e,k,m,q⟩)
    simp [exchange,show c e ≠ a from fun u => n (Or.inl u),show c e ≠ b from fun u => n (Or.inr u)]
  · rfl

theorem recolour (p : Proper I c) (a b : C) (x : V) : Proper I (toggle I c a b x) := by
  intro y e f m k eq
  apply p y e f m k
  by_cases r : Reach (Touch I c a b) x y
  · rw [here m r,here k r] at eq
    simpa only [invol] using congrArg (exchange a b) eq
  · rwa [away m r,away k r] at eq

theorem changed (h : Free I c x a) (b : C) : Free I (toggle I c a b x) x b := by
  intro e m eq
  rw [here m (.start)] at eq
  have r := congrArg (exchange a b) eq
  rw [invol,show exchange a b b = a by unfold exchange; split <;> simp_all] at r
  exact h e m r


def Blocked (I : E → V → Prop) (x y : V) :=
  ∀ c, Proper I c → ∀ i, Free I c x i → Free I c y i → False

theorem forced_path (p : Proper I c) (k : Blocked I x y)
    (u : Free I c x a) (v : Free I c y b) : Reach (Touch I c a b) x y := by
  apply Classical.byContradiction
  intro r
  apply k _ (recolour p a b x) b (changed u b)
  intro e m
  rw [away m r]
  exact v e m

theorem exchange_third (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (u : Free I c x a) (v : Free I c y b) (w : Free I c z a) :
    ∃ d, Proper I d ∧ Free I d y b ∧ Free I d z b ∧ ∀ e, I e x → d e = c e := by
  have r := forced_path p k u v
  have sym : ∀ s t, Reach (Touch I c a b) s t → Reach (Touch I c a b) t s := by
    intro s t g
    have rev : ∀ f, Reach (Touch I c a b) f t → Reach (Touch I c a b) f s := by
      induction g with
      | start => exact fun _ h => h
      | step _ j ih => exact fun _ h => ih _ (.step h (symm_touch _ _ j))
    exact rev t .start
  have n : ¬ Reach (Touch I c a b) z x := by
    intro t
    exact (no_third symm_touch (thin_touch p q) (tip_touch p q (Or.inl u))
      (tip_touch p q (Or.inr v)) (tip_touch p q (Or.inl w)) xy r (sym _ _ t)).elim zx zy
  have m : ¬ Reach (Touch I c a b) z y := by
    intro t
    apply n
    have trans : ∀ t, Reach (Touch I c a b) y t → Reach (Touch I c a b) z t := by
      intro i a
      induction a with
      | start => assumption
      | step _ j ih => exact .step ih j
    exact trans _ (sym _ _ r)
  refine ⟨_,recolour p a b z,?_,changed w b,fun _ e => away e n⟩
  intro e j
  rw [away j m]
  exact v e j

theorem four : ∀ a b d t : C, a ≠ b → a ≠ d → a ≠ t → b ≠ d → b ≠ t → d ≠ t →
    ∀ i : C, i = a ∨ i = b ∨ i = d ∨ i = t := by decide

/-- After deleting xy, the edge xz can absorb a repeated colour at x,
or the repeated colour can be made absent at z. -/
theorem one_repeat {e : E} {d m : C} (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (ex : I e x) (ez : I e z)
    (u : Free I c x a) (v : Free I c y b) (v' : Free I c y d) (bd : b ≠ d)
    (w : Free I c z m) :
    ∃ c' t, Proper I c' ∧ Free I c' y t ∧ (c' e = t ∨ Free I c' z t) := by
  by_cases eb : c e = b
  · exact ⟨c,b,p,v,Or.inl eb⟩
  by_cases ed : c e = d
  · exact ⟨c,d,p,v',Or.inl ed⟩
  have ab : a ≠ b := by intro eq; subst b; exact k c p a u v
  have ad : a ≠ d := by intro eq; subst d; exact k c p a u v'
  rcases four a b d (c e) ab ad (Ne.symm (u e ex)) bd (Ne.symm eb) (Ne.symm ed) m with r|r|r|r
  · subst m
    obtain ⟨c',p',v₁,w₁,_⟩ := exchange_third p q k xy zx zy u v w
    exact ⟨c',b,p',v₁,Or.inr w₁⟩
  · subst m; exact ⟨c,b,p,v,Or.inr w⟩
  · subst m; exact ⟨c,d,p,v',Or.inr w⟩
  · exact False.elim (w e ez r.symm)

end Majority.Chain


namespace Majority.Chain
open scoped Classical
variable {V E : Type} {I : E → V → Prop} {c : E → C} {a b d m : C}
  {x y z w : V} {e f : E}

theorem back {R : V → V → Prop} (sym : ∀ i j, R i j → R j i) (r : Reach R x y)
    (s : Reach R z y) : Reach R z x := by
  induction r with
  | start => exact s
  | step _ u ih => exact ih (.step s (sym _ _ u))

theorem isolated (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (u : Free I c x a) (v : Free I c y b) (w : Free I c z b) :
    ¬ Reach (Touch I c b a) z x ∧ ¬ Reach (Touch I c b a) z y := by
  have r := forced_path p (show Blocked I y x from fun i h t j l => k i h t l j) v u
  have n : ¬ Reach (Touch I c b a) z y := by
    intro t
    exact (no_third symm_touch (thin_touch p q) (tip_touch p q (Or.inl v))
      (tip_touch p q (Or.inr u)) (tip_touch p q (Or.inl w)) (Ne.symm xy) r
      (back symm_touch t .start)).elim zy zx
  exact ⟨fun h => n (back symm_touch r h),n⟩

theorem rotate (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (zx : z ≠ x) (_zy : z ≠ y) (ex : I e x) (ez : I e z)
    (u : Free I c x a) (v : Free I c y (c e)) (s : Free I c z a) : False := by
  let g := fun f => if f = e then a else c f
  have both : ∀ i, I e i → Free I c i a := by
    intro i j
    by_cases h : x = i
    · exact h ▸ u
    exact q e x z i ex ez j (Ne.symm zx) h ▸ s
  have proper : Proper I g := by
    intro i f l r t eq
    dsimp only [g] at eq
    split at eq <;> split at eq
    · exact ‹f = e›.trans (Eq.symm ‹l = e›)
    · subst f; exact False.elim (both i r l t eq.symm)
    · subst l; exact False.elim (both i t f r eq)
    · exact p i f l r t eq
  apply k g proper (c e)
  · intro j t eq
    dsimp only [g] at eq
    split at eq
    · exact u e ex eq.symm
    · exact ‹j ≠ e› (p x j e t ex eq)
  · intro j t eq
    dsimp only [g] at eq
    split at eq
    · exact u e ex eq.symm
    · exact v j t eq

theorem fan_disjoint (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (ex : I e x) (ez : I e z)
    (u : Free I c x a) (v : Free I c y (c e)) (s : Free I c z m) :
    ¬ Free I c x m ∧ ¬ Free I c y m := by
  refine ⟨fun t => rotate p q k zx zy ex ez t v s,?_⟩
  intro t
  obtain ⟨l,r⟩ := isolated p q k xy zx zy u t s
  apply rotate (recolour p m a z) q k zx zy ex ez _ _ (changed s a)
  · intro i j
    rw [away j l]
    exact u i j
  · intro i j
    rw [away j r,away ex l]
    exact v i j

theorem stay_free (t : Free I c y d) (da : d ≠ a) (db : d ≠ b) :
    Free I (toggle I c a b x) y d := by
  intro e j
  by_cases r : Reach (Touch I c a b) x y
  · rw [here j r]
    unfold exchange
    split
    · exact Ne.symm db
    split
    · exact Ne.symm da
    exact t e j
  rw [away j r]
  exact t e j

theorem fan_pair (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y) (zw : z ≠ w)
    (ex : I e x) (ez : I e z) (fx : I f x) (fw : I f w)
    (u : Free I c x a) (v : Free I c y (c e)) (t : Free I c y (c f))
    (s : Free I c z m) (l : Free I c w m) : False := by
  have one : ∀ {i : V} {g : E}, i ≠ x → i ≠ y → I g x → I g i → Free I c y (c g) →
      Free I c i m → Reach (Touch I c m a) i x := by
    intro i g ix iy gx gi v' s'
    apply Classical.byContradiction
    intro n
    apply rotate (recolour p m a i) q k ix iy gx gi _ _ (changed s' a)
    · intro j h
      rw [away h n]
      exact u j h
    · rw [away gx n]
      exact stay_free v' (s' g gi) (u g gx)
  have r := one zx zy ex ez v s
  have r' := one wx wy fx fw t l
  exact (no_third symm_touch (thin_touch p q) (tip_touch p q (Or.inr u))
    (tip_touch p q (Or.inl s)) (tip_touch p q (Or.inl l)) (Ne.symm zx)
    (back symm_touch r .start) (back symm_touch r' .start)).elim wx (Ne.symm zw)


def Full (I : E → V → Prop) (c : E → C) (z : V) := ∀ i, ¬ Free I c z i

theorem no_fifth (a b d t m : C) (ab : a ≠ b) (ad : a ≠ d) (at' : a ≠ t)
    (bd : b ≠ d) (bt : b ≠ t) (dt : d ≠ t)
    (ma : m ≠ a) (mb : m ≠ b) (md : m ≠ d) : m = t :=
  (((four a b d t ab ad at' bd bt dt m).resolve_left ma).resolve_left mb).resolve_left md

theorem fan_two (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y) (zw : z ≠ w)
    (ex : I e x) (ez : I e z) (fx : I f x) (fw : I f w)
    (u : Free I c x a) (v : Free I c y (c e)) (t : Free I c y (c f)) :
    Full I c z ∨ Full I c w := by
  have ef : c e ≠ c f := by
    intro eq
    have := p x e f ex fx eq
    subst f
    exact zw (q e x z w ex ez fw (Ne.symm zx) (Ne.symm wx))
  by_cases r : Full I c z
  · exact Or.inl r
  obtain ⟨i,s⟩ : ∃ i, Free I c z i := Classical.byContradiction
    (fun n => r (fun i j => n ⟨i,j⟩))
  right
  intro j l
  obtain ⟨ix,iy⟩ := fan_disjoint p q k xy zx zy ex ez u v s
  obtain ⟨jx,jy⟩ := fan_disjoint p q k xy wx wy fx fw u t l
  have neq : ∀ {i a : C} {v : V}, (¬ Free I c v i) → Free I c v a → i ≠ a :=
    fun h g eq => h (eq.symm ▸ g)
  have eq := no_fifth a (c e) (c f) i j (Ne.symm (u e ex)) (Ne.symm (u f fx))
    (Ne.symm (neq ix u)) ef (Ne.symm (neq iy v)) (Ne.symm (neq iy t))
    (neq jx u) (neq jy v) (neq jy t)
  subst j
  exact fan_pair p q k zx zy wx wy zw ex ez fx fw u v t s l

theorem fan_three (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (ex : I e x) (ez : I e z)
    (u : Free I c x a) (v : Free I c y (c e))
    (s : Free I c x b ∨ Free I c y b) (t : Free I c x d ∨ Free I c y d)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (eb : c e ≠ b) (ed : c e ≠ d) :
    Full I c z := by
  intro i l
  obtain ⟨ix,iy⟩ := fan_disjoint p q k xy zx zy ex ez u v l
  have neq : ∀ {j : C}, Free I c x j ∨ Free I c y j → i ≠ j := by
    intro j h eq
    subst j
    exact h.elim ix iy
  exact neq t (no_fifth a (c e) b d i (Ne.symm (u e ex)) ab ad eb ed bd
    (neq (Or.inl u)) (neq (Or.inr v)) (neq s))


theorem fan_rotate_twice (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (_wy : w ≠ y)
    (ex : I e x) (ez : I e z) (fx : I f x) (fw : I f w)
    (u : Free I c x a) (v : Free I c y (c e)) (s : Free I c z (c f))
    (l : Free I c w a) : False := by
  let g := fun i => if i = f then a else c i
  have both : ∀ i, I f i → Free I c i a := by
    intro i j
    by_cases h : x = i
    · exact h ▸ u
    exact q f x w i fx fw j (Ne.symm wx) h ▸ l
  have proper : Proper I g := by
    intro i j r h t eq
    dsimp only [g] at eq
    split at eq <;> split at eq
    · exact ‹j = f›.trans (Eq.symm ‹r = f›)
    · subst j; exact False.elim (both i h r t eq.symm)
    · subst r; exact False.elim (both i t j h eq)
    · exact p i j r h t eq
  have ge : g e = c e := if_neg (by intro eq; subst e; exact s f ez rfl)
  apply rotate proper q k zx zy ex ez (a:=c f)
  · intro j t eq
    dsimp only [g] at eq
    split at eq
    · exact u f fx eq.symm
    · exact ‹j ≠ f› (p x j f t fx eq)
  · rw [ge]
    intro j t eq
    dsimp only [g] at eq
    split at eq
    · exact u e ex eq.symm
    · exact v j t eq
  · intro j t eq
    dsimp only [g] at eq
    split at eq
    · exact u f fx eq.symm
    · exact s j t eq

theorem fan_extend (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y)
    (ex : I e x) (ez : I e z) (fx : I f x) (fw : I f w)
    (u : Free I c x a) (v : Free I c y (c e)) (s : Free I c z (c f))
    (l : Free I c w m) (t : Free I c y m) : False := by
  obtain ⟨lx,ly⟩ := isolated p q k xy wx wy u t l
  have r := recolour p m a w
  have xu : Free I (toggle I c m a w) x a := by
    intro i j
    rw [away j lx]
    exact u i j
  have yv : Free I (toggle I c m a w) y (toggle I c m a w e) := by
    intro i j
    rw [away j ly,away ex lx]
    exact v i j
  have zs : Free I (toggle I c m a w) z (toggle I c m a w f) := by
    rw [away fx lx]
    exact stay_free s (l f fw) (u f fx)
  exact fan_rotate_twice r q k zx zy wx wy ex ez fx fw xu yv zs (changed l a)

theorem fan_next_full (p : Proper I c) (q : PairwiseEnds I) (k : Blocked I x y)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y)
    (ex : I e x) (ez : I e z) (fx : I f x) (fw : I f w)
    (u : Free I c x a) (v : Free I c y (c e)) (s : Free I c z (c f))
    (t : Free I c y d) (ne : c e ≠ d) : Full I c w := by
  obtain ⟨_,ny⟩ := fan_disjoint p q k xy zx zy ex ez u v s
  have ad : a ≠ d := by intro eq; subst d; exact k c p a u t
  have fd : c f ≠ d := by intro eq; subst d; exact ny t
  intro i l
  rcases four a (c e) (c f) d (Ne.symm (u e ex)) (Ne.symm (u f fx)) ad (s e ez) ne fd i with r|r|r|r
  · subst i; exact fan_rotate_twice p q k zx zy wx wy ex ez fx fw u v s l
  · subst i; exact fan_extend p q k xy zx zy wx wy ex ez fx fw u v s l v
  · exact l f fw r.symm
  · subst i; exact fan_extend p q k xy zx zy wx wy ex ez fx fw u v s l t
end Majority.Chain


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G : Net V α} {x y v w : V} {e f g : α}

def Live (G : Net V α) (v : V) :=
  v ∈ G.vs ∧ 3 ≤ (G.atV v).d ∧ ¬ Late G v

open scoped Classical in
noncomputable def branches (G : Net V α) : Net V α :=
  ⟨G.vs.filter (fun v => decide (Live G v)),G.atV⟩

theorem mem_branches : v ∈ (branches G).vs ↔ Live G v := by
  simp only [branches,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

theorem branch_edge (j : joins (branches G) f v w) : joins G f v w :=
  ⟨(mem_branches.mp j.1).1,(mem_branches.mp j.2.1).1,j.2.2⟩

theorem direct_live (h : Legal G) (j : joins G f v w)
    (d : 3 ≤ (G.atV v).d) (n : (G.atV w).d ≠ 2) : Live G v :=
  ⟨j.1,d,fun l => n (late_other h l j)⟩

theorem survive (h : Legal G) (j : joins G f v w)
    (d : 3 ≤ (G.atV v).d) (n : 3 ≤ (G.atV w).d) : joins (branches G) f v w :=
  ⟨mem_branches.mpr (direct_live h j d (by omega)),
   mem_branches.mpr (direct_live h (flip_join j) n (by omega)),j.2.2⟩

theorem live_two (h : Legal G) (t : TwoCubic G) : TwoCubic (branches G) := by
  intro v m d
  change (G.atV v).d = 4 at d
  obtain ⟨a,b,u,z,ne,uz,j,l,k,r⟩ := t v (mem_branches.mp m).1 d
  exact ⟨a,b,u,z,ne,uz,survive h j (by omega) (by omega),l,
    survive h k (by omega) (by omega),r⟩

inductive Kind where
  | mark
  | temp
  | apart
  deriving DecidableEq

abbrev Wiring (V α : Type) := Kind → V → α → V → α → Prop

/-- Only links with a requirement on both terminals are retained.
All other single incidences are stubs. -/
inductive Wire (G : Net V α) : Kind → V → α → V → α → Prop
  | mark {v₀ w₀ x₀ f₀ g₀} : Live G v₀ → Live G w₀ → Port G g₀ x₀ f₀ v₀ → joins G g₀ x₀ w₀ →
      Wire G .mark v₀ f₀ w₀ g₀
  | temp {v₀ w₀ e₀ f₀ g₀} : Active G e₀ → Link G e₀ f₀ v₀ g₀ w₀ → Wire G .temp v₀ f₀ w₀ g₀
  | apart {v₀ w₀ x₀ y₀ e₀ f₀ g₀} : Live G v₀ → Live G w₀ → Three G e₀ x₀ y₀ f₀ v₀ g₀ w₀ →
      ((G.atV v₀).d ≠ 3 ∨ (G.atV w₀).d ≠ 3) → Wire G .apart v₀ f₀ w₀ g₀

variable {k l : Kind} {u z : V} {a b : α}

theorem wire_rev (s : Wire G k v f w g) : Wire G k w g v f := by
  cases s with
  | mark m n r j => exact .mark n m (rev_port r j) r.2.2.2
  | temp d t => exact .temp d (rev_link t)
  | apart m n t d => exact .apart n m (rev_three t) d.symm

theorem link_live (p : plain G) (h : Legal G) (s : Active G e) (t : Link G e f v g w) :
    Live G v := ⟨(link_mem t).2,by rw [t.2.1]; omega,not_late p h s ⟨f,g,w,t⟩⟩

theorem wire_port (p : plain G) (h : Legal G) (s : Wire G k v f w g) :
    Live G v ∧ ∃ x, joins G f x v ∧ (G.atV x).d = 2 := by
  cases s with
  | mark m _ r _ => exact ⟨m,_,r.2.2.2,r.1⟩
  | temp d t =>
    have l := link_live p h d t
    obtain ⟨_,_,_,x,y,r⟩ := t
    exact ⟨l,x,r.left.2.2.2,r.left.1⟩
  | apart m _ t _ => exact ⟨m,_,t.left.2.2.2,t.left.1⟩

theorem wire_single (p : plain G) (h : Legal G) (s : Wire G k v f w g)
    (m : u ∈ (branches G).vs) (i : f ∈ ((branches G).atV u).edges) : u = v := by
  obtain ⟨_,x,j,d⟩ := wire_port p h s
  have r := mem_branches.mp m
  rcases ends h j r.1 i with eq|eq
  · subst u; have := r.2.1; omega
  · exact eq

theorem mark_once (p : plain G) (h : Legal G)
    (r : Port G g x f v) (j : joins G g x w) (t : Port G b y f v) (q : joins G b y z) :
    w = z ∧ g = b := by
  have eq := h.unique _ _ _ _ (flip_join r.2.2.2) (flip_join t.2.2.2)
  subst y
  exact (port_unique p h (rev_port r j) (rev_port t q)).symm

theorem mark_disjoint (p : plain G) (h : Legal G)
    (r : Port G g x f v) (j : joins G g x w) (m : Live G w)
    {i o : V} (t : Three G e i o f v b z) : False := by
  have n := m.2.1
  obtain ⟨eq,_⟩ := mark_once p h r j t.left t.middle
  subst o
  have := t.right.1
  omega

theorem cubic_disjoint (p : plain G) (h : Legal G) (r : Link G e f v g w)
    {i : α} (t : Three G i x y f v b z) (m : (G.atV v).d ≠ 3 ∨ (G.atV z).d ≠ 3) : False := by
  obtain ⟨_,d,q,_,_,s⟩ := r
  have eq := (from_terminal p h s t).2.2.2
  exact m.elim (fun n => n d) (fun n => n (eq ▸ q))

theorem wire_unique (p : plain G) (h : Legal G) (s : Wire G k v f w g)
    (r : Wire G l v f z b) : k = l ∧ w = z ∧ g = b := by
  cases s with
  | mark _ m i j =>
    cases r with
    | mark _ _ t q => exact ⟨rfl,mark_once p h i j t q⟩
    | temp _ t =>
      obtain ⟨_,_,_,_,_,d⟩ := t
      exact False.elim (mark_disjoint p h i j m d)
    | apart _ _ t _ => exact False.elim (mark_disjoint p h i j m t)
  | temp _ t =>
    cases r with
    | mark _ m i j =>
      obtain ⟨_,_,_,_,_,d⟩ := t
      exact False.elim (mark_disjoint p h i j m d)
    | temp _ q => exact ⟨rfl,(link_once p h t q).2.2.symm⟩
    | apart _ _ q d => exact False.elim (cubic_disjoint p h t q d)
  | apart _ _ t d =>
    cases r with
    | mark _ m i j => exact False.elim (mark_disjoint p h i j m t)
    | temp _ q => exact False.elim (cubic_disjoint p h q t d)
    | apart _ _ q _ => exact ⟨rfl,(from_terminal p h t q).2.2.symm⟩

theorem three_labels (h : Legal G) (t : Three G e x y f v g w) : f ≠ g := by
  intro eq
  subst g
  rcases ends h t.left.2.2.2 t.middle.2.1 t.right.2.2.2.2.2.2.1 with k|k
  · exact t.middle.2.2.1 k.symm
  · subst y; exact t.branchL t.right.1

theorem wire_labels (h : Legal G) (s : Wire G k v f w g) : f ≠ g := by
  cases s with
  | mark _ _ r _ => exact r.2.2.1
  | temp _ t =>
    obtain ⟨_,_,_,_,_,d⟩ := t
    exact three_labels h d
  | apart _ _ t _ => exact three_labels h t

theorem no_mark_loop (h : Legal G) (s : Wire G .mark v f w g) : v ≠ w := by
  cases s with
  | mark _ _ r j =>
    intro eq
    subst w
    exact r.2.2.1 (h.simple _ _ _ _ r.2.2.2 j)

/-- The branch graph permits one-ended labels. Only direct edges share
a label. Each wire matches two otherwise single labels. -/
structure System (B : Net V α) (W : Wiring V α) (S : α → V → Prop) : Prop where
  plainB : plain B
  range : ∀ v ∈ B.vs, 3 ≤ (B.atV v).d ∧ (B.atV v).d ≤ 4
  once : ∀ v ∈ B.vs, ∀ e ∈ (B.atV v).edges, tally (B.atV v).edges (fun f => f == e) = 1
  unique : ∀ e v w u, joins B e v w → joins B e v u → w = u
  simple : ∀ e f v w, joins B e v w → joins B f v w → e = f
  two : TwoCubic B
  rev : ∀ k v f w g, W k v f w g → W k w g v f
  inc : ∀ k v f w g, W k v f w g → v ∈ B.vs ∧ f ∈ (B.atV v).edges ∧ f ≠ g
  single : ∀ k v f w g, W k v f w g → ∀ u ∈ B.vs, f ∈ (B.atV u).edges → u = v
  det : ∀ k v f w g l z b, W k v f w g → W l v f z b → k = l ∧ w = z ∧ g = b
  loopless : ∀ v f w g, W .mark v f w g → v ≠ w
  apart : ∀ v f w g, W .apart v f w g → (B.atV v).d = 4 ∨ (B.atV w).d = 4
  temp : ∀ v f w g, W .temp v f w g → v ≠ w ∧ (B.atV v).d = 3 ∧ (B.atV w).d = 3 ∧
    ((S f v ∧ ¬ S g w) ∨ (S g w ∧ ¬ S f v))
  allowed : ∀ f v, S f v → ∃ w g, W .temp v f w g
  inject : ∀ f g v, S f v → S g v → f = g

theorem branch_system (p : plain G) (h : Legal G) (t : TwoCubic G)
    {pick : α → Option V} (o : Oriented G pick) :
    System (branches G) (Wire G) (Head G pick) := by
  constructor
  · exact p
  · intro v m
    have r := mem_branches.mp m
    exact ⟨r.2.1,(h.bound v r.1).1⟩
  · exact fun v m => h.once v (mem_branches.mp m).1
  · exact fun _ _ _ _ j k => h.unique _ _ _ _ (branch_edge j) (branch_edge k)
  · exact fun _ _ _ _ j k => h.simple _ _ _ _ (branch_edge j) (branch_edge k)
  · exact live_two h t
  · exact fun _ _ _ _ _ r => wire_rev r
  · intro k v f w g r
    obtain ⟨m,_,j,_⟩ := wire_port p h r
    exact ⟨mem_branches.mpr m,j.2.2.2.2,wire_labels h r⟩
  · exact fun _ _ _ _ _ s _ => wire_single p h s
  · exact fun _ _ _ _ _ _ _ _ => wire_unique p h
  · exact fun _ _ _ _ => no_mark_loop h
  · intro v f w g r
    cases r with
    | apart a b _ n =>
      change (G.atV v).d = 4 ∨ (G.atV w).d = 4
      have va := a.2.1
      have vb := b.2.1
      have da := (h.bound v a.1).1
      have db := (h.bound w b.1).1
      omega
  · intro v f w g r
    cases r with
    | temp a l => exact ⟨l.1,l.2.1,l.2.2.1,one_head p h o a l⟩
  · rintro f v ⟨e,g,w,a,l,_⟩
    exact ⟨w,g,.temp a l⟩
  · exact (selected p h o).unique

end Majority.Split


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {G B : Net V α} {x y v w : V} {e f g : α} {W : Wiring V α} {S : α → V → Prop}
  {c : α → C} {pick : α → Option V}

def Goes (B : Net V α) (c : α → C) (v : V) (f : α) (t : C) :=
  ∀ i, 2 * (bit (t == i) + off B c v f i) ≤ (B.atV v).d

structure Assignment (B : Net V α) (W : Wiring V α) (S : α → V → Prop) (c : α → C) : Prop where
  cap : BranchCap B c
  defend : ∀ f v w, joins B f v w → ∀ i, off B c v f i = 2 →
    off B c w f i + 3 ≤ (B.atV w).d
  mark : ∀ v f w g, W .mark v f w g →
    (Goes B c v f (c g))
  apart : ∀ v f w g, W .apart v f w g → c f ≠ c g
  temp : ∀ v f w g, W .temp v f w g → S f v → Missing B c v (c g)

theorem deg_bounds (p : plain G) (h : Legal G) (j : joins G f v w) :
    1 ≤ (G.atV v).d ∧ (G.atV v).d ≤ 4 := by
  refine ⟨?_,(h.bound v j.1).1⟩
  simp [Cell.d,p v]; have := List.length_pos_of_mem j.2.2.2.1; omega

theorem leaf_off (p : plain G) (h : Legal G) (j : joins G f v w)
    (d : (G.atV v).d = 1) (c : α → C) (i : C) : off G c v f i = 0 := by
  have t := lower h p j.1 j.2.2.2.1
  have r : ((eraseEdge G f).atV v).edges.length = 0 := by
    rw [d] at t
    simpa [Cell.d,eraseEdge] using t
  unfold off
  rw [List.length_eq_zero_iff.mp r]
  rfl

theorem at_branch (h : Legal G) (a : BranchCap (branches G) c)
    (j : joins G f v w) (n : (G.atV w).d ≠ 2) (u : 3 ≤ (G.atV v).d) (i : C) :
    off G c v f i + 2 ≤ (G.atV v).d := by
  have m := mem_branches.mpr (direct_live h j u n)
  have z := hits_decomp h j.1 j.2.2.2.1 c i
  have k := a v m i
  change ((G.atV v).d = 3 → hits c (G.atV v).edges i ≤ 1) ∧
    ((G.atV v).d = 4 → hits c (G.atV v).edges i ≤ 2) at k
  have := (h.bound v j.1).1
  omega

theorem direct_budget (p : plain G) (h : Legal G) (a : BranchCap (branches G) c)
    (j : joins G f v w) (n : (G.atV w).d ≠ 2) (m : (G.atV v).d ≠ 2) (i : C) :
    ((G.atV v).d = 1 ∧ off G c v f i = 0) ∨
    (3 ≤ (G.atV v).d ∧ (G.atV v).d ≤ 4 ∧ off G c v f i + 2 ≤ (G.atV v).d) := by
  obtain ⟨l,r⟩ := deg_bounds p h j
  by_cases q : (G.atV v).d = 1
  · exact Or.inl ⟨q,leaf_off p h j q c i⟩
  exact Or.inr ⟨by omega,r,at_branch h a j n (by omega) i⟩

theorem assignment_direct (p : plain G) (h : Legal G)
    (d : ¬ ∃ e x y, Pendant G e x y) (a : Assignment (branches G) W S c) : Direct G c := by
  intro f v w j m n i
  rw [test_iff h j]
  have r := direct_budget p h a.cap j n m i
  have t := direct_budget p h a.cap (flip_join j) m n i
  have l : (G.atV v).d = 4 → (G.atV w).d ≠ 1 := fun q z => d ⟨f,v,w,j,q,z⟩
  have k : (G.atV w).d = 4 → (G.atV v).d ≠ 1 := fun q z => d ⟨f,w,v,flip_join j,q,z⟩
  by_cases u : 3 ≤ (G.atV v).d ∧ 3 ≤ (G.atV w).d
  · have s := survive h j u.1 u.2
    have e : off G c v f i = 2 → off G c w f i + 3 ≤ (G.atV w).d :=
      a.defend f v w s i
    have z : off G c w f i = 2 → off G c v f i + 3 ≤ (G.atV v).d :=
      a.defend f w v (flip_join s) i
    omega
  omega

theorem assignment_short (p : plain G) (h : Legal G)
    (a : Assignment (branches G) (Wire G) S c) : Short G c := by
  intro e x f v w r j m n
  have q := rev_port r j
  have lv := (port_degrees h p r).1
  have lw := (port_degrees h p q).1
  have u : Live G v := ⟨r.2.2.2.2.1,by omega,early_short p h r j n⟩
  have t : Live G w := ⟨j.2.1,by omega,early_short p h q r.2.2.2 m⟩
  exact a.mark v f w e (.mark u t r j)

theorem assignment_mixed (p : plain G) (h : Legal G)
    (a : Assignment (branches G) (Wire G) S c) (t : Three G e x y f v g w)
    (d : (G.atV v).d ≠ 3 ∨ (G.atV w).d ≠ 3) : c f ≠ c g := by
  have lv := (port_degrees h p t.left).1
  have lw := (port_degrees h p t.right).1
  have m := t.branchL
  have n := t.branchR
  have u : Live G v := by
    refine ⟨t.left.2.2.2.2.1,by omega,fun l => ?_⟩
    have r := late_link p h l t
    exact d.elim (fun q => q r.2.1) (fun q => q r.2.2.1)
  have z : Live G w := by
    refine ⟨t.right.2.2.2.2.1,by omega,fun l => ?_⟩
    have r := late_link p h l (rev_three t)
    exact d.elim (fun q => q r.2.2.1) (fun q => q r.2.1)
  exact a.apart v f w g (.apart u z t d)

theorem lift_assignment (p : plain G) (h : Legal G)
    (d : ¬ ∃ e x y, Pendant G e x y)
    (a : Assignment (branches G) (Wire G) (Head G pick) c) : OrientedSolution G pick := by
  refine ⟨c,⟨?_,assignment_direct p h d a,assignment_short p h a,
    fun _ _ _ _ _ _ _ => assignment_mixed p h a⟩,?_⟩
  · intro v m n i
    by_cases q : 3 ≤ (G.atV v).d
    · exact a.cap v (mem_branches.mpr ⟨m,q,n⟩) i
    exact ⟨fun _ => by omega,fun _ => by omega⟩
  · intro e f v g w r t
    exact a.temp v f w g (.temp r t)

def SystemGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (B : Net V α) (W : Wiring V α) (S : α → V → Prop), System B W S →
      ∃ c, Assignment B W S c

theorem of_system (core : SystemGoal) : Conjecture14 := by
  apply of_oriented
  intro V α _ _ _ _ G h p t d pick o
  obtain ⟨c,a⟩ := core V α _ _ _ (branch_system p h t o)
  exact lift_assignment p h d a

end Majority.Split


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {v w : V} {e f g : α} {W : Wiring V α} {S : α → V → Prop}
  {c b : α → C} {k : Kind}

theorem sys_count (h : System B W S) (m : v ∈ B.vs) (a : f ∈ (B.atV v).edges)
    (c : α → C) (i : C) : hits c (B.atV v).edges i = off B c v f i + bit (c f == i) := by
  have t := remove_one (B.atV v).edges f (fun g => c g == i)
  rw [h.once v m f a,Nat.mul_one] at t
  unfold off
  rw [hits_filter,hits_filter]
  exact t.symm

theorem selected_site (h : System B W S) (a : S e v) :
    v ∈ B.vs ∧ e ∈ (B.atV v).edges ∧ (B.atV v).d = 3 ∧
    ∀ w ∈ B.vs, e ∈ (B.atV w).edges → w = v := by
  obtain ⟨w,g,r⟩ := h.allowed e v a
  obtain ⟨m,n,_⟩ := h.inc _ _ _ _ _ r
  exact ⟨m,n,(h.temp _ _ _ _ r).2.1,h.single _ _ _ _ _ r⟩

theorem site_unique (h : System B W S) (a : S e v) (d : S e w) : v = w :=
  (selected_site h d).2.2.2 v (selected_site h a).1 (selected_site h a).2.1

theorem wire_fixed (h : System B W S) (r : W k v f w g) (n : k ≠ .temp) : ¬ S f v := by
  intro s
  obtain ⟨z,i,t⟩ := h.allowed f v s
  exact n (h.det _ _ _ _ _ _ _ _ r t).1

def Quiet (S : α → V → Prop) (v : V) := ∀ f, ¬ S f v

structure Switched (B : Net V α) (S : α → V → Prop) (c b : α → C) : Prop where
  fixed : ∀ v ∈ B.vs, ∀ e ∈ (B.atV v).edges, ¬ S e v → b e = c e
  fresh : ∀ e v, S e v → Missing B c v (b e) ∧ c e ≠ b e

open scoped Classical in
theorem switch_exists (h : System B W S) (c : α → C) : ∃ b, Switched B S c b := by
  have q : ∀ e, ∃ t, ((∀ v, ¬ S e v) → t = c e) ∧
      ∀ v, S e v → Missing B c v t ∧ c e ≠ t := by
    intro e
    by_cases n : ∃ v, S e v
    · obtain ⟨v,a⟩ := n
      obtain ⟨_,m,d,_⟩ := selected_site h a
      obtain ⟨t,nt,u⟩ := absent h.plainB d m c
      refine ⟨t,fun z => (z v a).elim,?_⟩
      intro w r
      have := site_unique h a r
      subst w
      exact ⟨u,nt⟩
    exact ⟨c e,fun _ => rfl,fun v r => (n ⟨v,r⟩).elim⟩
  refine ⟨fun e => Classical.choose (q e),?_,fun e => (Classical.choose_spec (q e)).2⟩
  intro v m e a n
  apply (Classical.choose_spec (q e)).1
  intro w r
  exact n ((selected_site h r).2.2.2 v m a ▸ r)

theorem switch_same (s : Switched B S c b) (m : v ∈ B.vs) (q : Quiet S v) : Same B b c v :=
  fun e a => s.fixed v m e a (q e)

theorem four_same (h : System B W S) (s : Switched B S c b) (m : v ∈ B.vs)
    (d : (B.atV v).d = 4) : Same B b c v := by
  apply switch_same s m
  intro e a
  have := (selected_site h a).2.2.1
  omega

theorem switch_identity (h : System B W S) (s : Switched B S c b) (a : S e v)
    (i : C) : hits b (B.atV v).edges i + bit (c e == i) =
      hits c (B.atV v).edges i + bit (b e == i) := by
  obtain ⟨m,n,_⟩ := selected_site h a
  have t : off B b v e i = off B c v e i :=
    off_agree i (fun g r j => s.fixed v m g r (fun z => j (h.inject _ _ _ z a)))
  rw [sys_count h m n,sys_count h m n c,t]
  omega

theorem switched_cap (h : System B W S) (s : Switched B S c b)
    (u : BranchCap B c) : BranchCap B b := by
  intro v m i
  by_cases n : ∃ e, S e v
  · obtain ⟨e,a⟩ := n
    have d := (selected_site h a).2.2.1
    have l := (u v m i).1 d
    have r := switch_identity h s a i
    have t := (s.fresh e v a).1
    unfold Missing at t
    by_cases eq : b e = i
    · rw [eq] at t
      rw [show bit (b e == i) = 1 by simp [bit,eq]] at r
      omega
    rw [show bit (b e == i) = 0 by simp [bit,eq]] at r
    omega
  rw [star_hits (switch_same s m (fun e a => n ⟨e,a⟩))]
  exact u v m i

theorem switched_missing (h : System B W S) (s : Switched B S c b)
    (u : BranchCap B c) (a : S e v) : Missing B b v (c e) := by
  obtain ⟨m,_,d,_⟩ := selected_site h a
  have r := switch_identity h s a (c e)
  have l := (u v m (c e)).1 d
  have ne := Ne.symm (s.fresh e v a).2
  simp [bit,ne] at r
  unfold Missing
  omega

end Majority.Split


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {v w : V} {e f g : α} {W : Wiring V α} {S : α → V → Prop}
  {c b : α → C} {k : Kind} {i : C}

/-- Either the forbidden colour is absent off the edge and the star
will not change, or the selected incidence will vacate that colour. -/
def ProtectedAt (B : Net V α) (S : α → V → Prop) (c : α → C) (v : V) (f : α) (i : C) :=
  (Quiet S v ∧ off B c v f i = 0) ∨ ∃ e, S e v ∧ c e = i

structure Seed (B : Net V α) (W : Wiring V α) (S : α → V → Prop) (c : α → C) : Prop where
  cap : BranchCap B c
  defend : ∀ f v w, joins B f v w → ∀ i, off B c v f i = 2 →
    ((B.atV w).d = 4 ∧ off B c w f i ≤ 1) ∨ ProtectedAt B S c w f i
  mark : ∀ v f w g, W .mark v f w g → c f = c g ∨
    ((B.atV v).d = 4 ∧ off B c v f (c g) ≤ 1) ∨ ProtectedAt B S c v f (c g)
  apart : ∀ v f w g, W .apart v f w g → c f ≠ c g
  temp : ∀ v f w g, W .temp v f w g → c f = c g

theorem off_bound (h : System B W S) (u : BranchCap B c) (m : v ∈ B.vs)
    (a : f ∈ (B.atV v).edges) (i : C) : off B c v f i + 2 ≤ (B.atV v).d := by
  have t := sys_count h m a c i
  have r := h.range v m
  have l := u v m i
  omega

theorem protected_off (h : System B W S) (s : Switched B S c b) (u : BranchCap B c)
    (m : v ∈ B.vs) (a : f ∈ (B.atV v).edges) (q : ProtectedAt B S c v f i) :
    off B b v f i = 0 := by
  rcases q with ⟨z,l⟩|⟨e,z,rfl⟩
  · rw [off_agree i (fun g j _ => switch_same s m z g j)]
    exact l
  have t := switched_missing h s u z
  unfold Missing at t
  rw [sys_count h m a] at t
  omega

theorem cover_off (h : System B W S) (s : Switched B S c b) (u : BranchCap B c)
    (m : v ∈ B.vs) (a : f ∈ (B.atV v).edges)
    (q : ((B.atV v).d = 4 ∧ off B c v f i ≤ 1) ∨ ProtectedAt B S c v f i) :
    off B b v f i + 3 ≤ (B.atV v).d := by
  rcases q with ⟨d,l⟩|t
  · rw [off_agree i (fun g j _ => four_same h s m d g j)]
    omega
  rw [protected_off h s u m a t]
  exact (h.range v m).1

theorem direct_switched (h : System B W S) (s : Switched B S c b) (u : Seed B W S c)
    (j : joins B f v w) (t : off B b v f i = 2) : off B b w f i + 3 ≤ (B.atV w).d := by
  have r := off_bound h (switched_cap h s u.cap) j.1 j.2.2.2.1 i
  have d : (B.atV v).d = 4 := by have := (h.range v j.1).2; omega
  rw [off_agree i (fun g l _ => four_same h s j.1 d g l)] at t
  exact cover_off h s u.cap j.2.1 j.2.2.2.2 (u.defend f v w j i t)

theorem unchanged_wire (h : System B W S) (s : Switched B S c b)
    (r : W k v f w g) (n : k ≠ .temp) : b f = c f := by
  obtain ⟨m,a,_⟩ := h.inc _ _ _ _ _ r
  exact s.fixed v m f a (wire_fixed h r n)

theorem mark_switched (h : System B W S) (s : Switched B S c b) (u : Seed B W S c)
    (r : W .mark v f w g) : Goes B b v f (b g) := by
  obtain ⟨m,a,_⟩ := h.inc _ _ _ _ _ r
  have cap := switched_cap h s u.cap
  have d := h.range v m
  intro i
  have l := off_bound h cap m a i
  by_cases eq : b g = i
  · subst i
    rw [show bit (b g == b g) = 1 by simp [bit]]
    rcases u.mark v f w g r with z|q
    · have bf : b f = b g := (unchanged_wire h s r (by decide)).trans
        (z.trans (unchanged_wire h s (h.rev _ _ _ _ _ r) (by decide)).symm)
      have t := sys_count h m a b (b g)
      rw [show bit (b f == b g) = 1 by simp [bit,bf]] at t
      have := cap v m (b g)
      omega
    rw [unchanged_wire h s (h.rev _ _ _ _ _ r) (by decide)]
    have := cover_off h s u.cap m a q
    omega
  rw [show bit (b g == i) = 0 by simp [bit,eq]]
  omega

theorem seed (h : System B W S) (u : Seed B W S c) : ∃ b, Assignment B W S b := by
  obtain ⟨b,s⟩ := switch_exists h c
  refine ⟨b,switched_cap h s u.cap,fun _ _ _ j _ => direct_switched h s u j,
    fun _ _ _ _ => mark_switched h s u,?_,?_⟩
  · intro v f w g r
    rw [unchanged_wire h s r (by decide),unchanged_wire h s (h.rev _ _ _ _ _ r) (by decide)]
    exact u.apart v f w g r
  · intro v f w g r a
    have q := ((h.temp v f w g r).2.2.2.resolve_right (fun k => k.2 a)).2
    obtain ⟨m,t,_⟩ := h.inc _ _ _ _ _ (h.rev _ _ _ _ _ r)
    rw [s.fixed w m g t q,← u.temp _ _ _ _ r]
    exact switched_missing h s u.cap a

def SeedGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (B : Net V α) (W : Wiring V α) (S : α → V → Prop), System B W S →
      ∃ c, Seed B W S c

theorem of_seed (core : SeedGoal) : Conjecture14 := by
  apply of_system
  intro V α _ _ _ _ B W S h
  obtain ⟨c,u⟩ := core V α B W S h
  exact seed h u

end Majority.Split


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {v w : V} {e f g : α} {W : Wiring V α} {S : α → V → Prop}
  {c : α → C} {k : Kind}

def Collapse (B : Net V α) (W : Wiring V α) (v : V) (f : α) (w : V) (g : α) :=
  W .temp v f w g ∨ (W .mark v f w g ∧ ((B.atV v).d = 3 ∨ (B.atV w).d = 3))

def Tie (B : Net V α) (W : Wiring V α) (f g : α) :=
  ∃ v w, Collapse B W v f w g

def Wing (W : Wiring V α) (f g : α) :=
  ∃ v w, W .apart v f w g ∧ v ≠ w

def bundle (B : Net V α) (W : Wiring V α) (f : α) : α → Prop :=
  fun g => f = g ∨ Tie B W f g

def hub (f g : α) : α → Prop := fun i => i = f ∨ i = g

theorem collapse_wire (r : Collapse B W v f w g) :
    ∃ k, W k v f w g ∧ k ≠ .apart := by
  rcases r with t|t
  · exact ⟨.temp,t,by decide⟩
  exact ⟨.mark,t.1,by decide⟩

theorem collapse_rev (h : System B W S) (r : Collapse B W v f w g) :
    Collapse B W w g v f := by
  rcases r with t|⟨t,d⟩
  · exact Or.inl (h.rev _ _ _ _ _ t)
  exact Or.inr ⟨h.rev _ _ _ _ _ t,d.symm⟩

theorem tie_rev (h : System B W S) (r : Tie B W f g) : Tie B W g f := by
  obtain ⟨v,w,t⟩ := r
  exact ⟨w,v,collapse_rev h t⟩

theorem wire_det (h : System B W S) {u z : V} {l : Kind}
    (r : W k v f w g) (t : W l u f z e) : v = u ∧ k = l ∧ w = z ∧ g = e := by
  obtain ⟨m,a,_⟩ := h.inc _ _ _ _ _ r
  have eq := h.single _ _ _ _ _ t _ m a
  subst u
  exact ⟨rfl,h.det _ _ _ _ _ _ _ _ r t⟩

theorem tie_det (h : System B W S) (r : Tie B W f g) (t : Tie B W f e) : g = e := by
  obtain ⟨_,_,a⟩ := r
  obtain ⟨_,_,b⟩ := t
  obtain ⟨_,i,_⟩ := collapse_wire a
  obtain ⟨_,j,_⟩ := collapse_wire b
  exact (wire_det h i j).2.2.2

theorem bundle_eq (h : System B W S) :
    bundle B W f = bundle B W g ↔ f = g ∨ Tie B W f g := by
  constructor
  · intro eq
    change bundle B W f g
    rw [eq]
    exact Or.inl rfl
  · rintro (eq|t)
    · rw [eq]
    funext a
    apply propext
    constructor
    · rintro (r|s)
      · subst a; exact Or.inr (tie_rev h t)
      exact Or.inl (tie_det h t s)
    · rintro (r|s)
      · subst a; exact Or.inr t
      exact Or.inl (tie_det h (tie_rev h t) s)

theorem tied_sites (h : System B W S) (r : Tie B W f g)
    (m : v ∈ B.vs) (a : f ∈ (B.atV v).edges)
    (n : w ∈ B.vs) (b : g ∈ (B.atV w).edges) : Collapse B W v f w g := by
  obtain ⟨i,j,t⟩ := r
  obtain ⟨k,s,_⟩ := collapse_wire t
  have eq := h.single _ _ _ _ _ s v m a
  have eq' := h.single _ _ _ _ _ (h.rev _ _ _ _ _ s) w n b
  subst i; subst j
  exact t

theorem bundle_inj (h : System B W S) (m : v ∈ B.vs)
    (a : f ∈ (B.atV v).edges) (b : g ∈ (B.atV v).edges)
    (eq : bundle B W f = bundle B W g) : f = g := by
  rcases (bundle_eq h).mp eq with r|r
  · exact r
  rcases tied_sites h r m a m b with s|s
  · exact False.elim ((h.temp _ _ _ _ s).1 rfl)
  exact False.elim (h.loopless _ _ _ _ s.1 rfl)

theorem wing_rev (h : System B W S) (r : Wing W f g) : Wing W g f := by
  obtain ⟨v,w,t,n⟩ := r
  exact ⟨w,v,h.rev _ _ _ _ _ t,Ne.symm n⟩

theorem wing_free (h : System B W S) (r : Wing W f g)
    (eq : bundle B W f = bundle B W e) : f = e := by
  obtain ⟨_,_,s,_⟩ := r
  rcases (bundle_eq h).mp eq with m|⟨_,_,t⟩
  · exact m
  obtain ⟨_,q,n⟩ := collapse_wire t
  exact False.elim (n (wire_det h q s).2.1)

theorem hub_rev (f g : α) : hub f g = hub g f := by
  funext i
  exact propext Or.comm

abbrev AuxNode (V α : Type) := V ⊕ (α → Prop)

inductive Inc (B : Net V α) (W : Wiring V α) : (α → Prop) → AuxNode V α → Prop where
  | branch {v₀ f₀} : v₀ ∈ B.vs → f₀ ∈ (B.atV v₀).edges → Inc B W (bundle B W f₀) (.inl v₀)
  | middle {f₀ g₀} : Wing W f₀ g₀ → Inc B W (bundle B W f₀) (.inr (hub f₀ g₀))


variable {P : α → Prop} {x y z : AuxNode V α}

theorem branch_iff : Inc B W P (.inl v) ↔
    v ∈ B.vs ∧ ∃ f ∈ (B.atV v).edges, P = bundle B W f := by
  constructor
  · intro j
    cases j with
    | branch m a => exact ⟨m,_,a,rfl⟩
  · rintro ⟨m,f,a,rfl⟩
    exact .branch m a

theorem middle_iff {Q : α → Prop} : Inc B W P (.inr Q) ↔
    ∃ f g, Wing W f g ∧ P = bundle B W f ∧ Q = hub f g := by
  constructor
  · intro j
    cases j with
    | middle r => exact ⟨_,_,r,rfl,rfl⟩
  · rintro ⟨f,g,r,rfl,rfl⟩
    exact .middle r

theorem wing_ends (h : System B W S) (r : W .apart v f w g) (n : v ≠ w)
    (j : Inc B W (bundle B W f) x) :
    x = .inl v ∨ x = .inr (hub f g) := by
  cases x with
  | inl a =>
    obtain ⟨m,e,t,q⟩ := branch_iff.mp j
    have eq := wing_free h ⟨v,w,r,n⟩ q
    subst e
    exact Or.inl (congrArg Sum.inl (h.single _ _ _ _ _ r a m t))
  | inr Q =>
    obtain ⟨i,e,⟨_,_,s,_⟩,q,rfl⟩ := middle_iff.mp j
    have eq := wing_free h ⟨v,w,r,n⟩ q
    subst i
    have d := (wire_det h r s).2.2.2
    subst e
    exact Or.inr rfl

theorem collapse_ends (h : System B W S) (r : Collapse B W v f w g)
    (j : Inc B W (bundle B W f) x) : x = .inl v ∨ x = .inl w := by
  obtain ⟨_,u,_⟩ := collapse_wire r
  cases x with
  | inl a =>
    obtain ⟨m,e,t,q⟩ := branch_iff.mp j
    rcases (bundle_eq h).mp q with eq|eq
    · subst e
      exact Or.inl (congrArg Sum.inl (h.single _ _ _ _ _ u a m t))
    have d := tie_det h ⟨v,w,r⟩ eq
    subst e
    exact Or.inr (congrArg Sum.inl (h.single _ _ _ _ _ (h.rev _ _ _ _ _ u) a m t))
  | inr Q =>
    obtain ⟨i,e,s,q,_⟩ := middle_iff.mp j
    have eq := wing_free h s q.symm
    subst i
    obtain ⟨_,_,s,_⟩ := s
    obtain ⟨_,l,n⟩ := collapse_wire r
    exact False.elim (n (wire_det h l s).2.1)

theorem two_only {T : Type} {a b x y z : T} (r : x = a ∨ x = b) (s : y = a ∨ y = b)
    (t : z = a ∨ z = b) (n : x ≠ y) (m : x ≠ z) : y = z := by
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> simp_all

theorem inc_ends (h : System B W S) : Majority.Chain.PairwiseEnds (Inc B W) := by
  intro P x y z i j k n m
  have rep : ∃ f, P = bundle B W f := by
    cases i with
    | branch _ _ => exact ⟨_,rfl⟩
    | middle _ => exact ⟨_,rfl⟩
  obtain ⟨f,rfl⟩ := rep
  by_cases a : ∃ g, Wing W f g
  · obtain ⟨g,v,w,r,t⟩ := a
    exact two_only (wing_ends h r t i) (wing_ends h r t j) (wing_ends h r t k) n m
  by_cases b : ∃ g, Tie B W f g
  · obtain ⟨g,v,w,r⟩ := b
    exact two_only (collapse_ends h r i) (collapse_ends h r j) (collapse_ends h r k) n m
  have all : ∀ u, Inc B W (bundle B W f) u →
      ∃ v, u = .inl v ∧ v ∈ B.vs ∧ f ∈ (B.atV v).edges := by
    intro u l
    cases u with
    | inl v =>
      obtain ⟨t,e,r,q⟩ := branch_iff.mp l
      have eq := ((bundle_eq h).mp q).resolve_right (fun g => b ⟨e,g⟩)
      exact ⟨v,rfl,t,eq.symm ▸ r⟩
    | inr Q =>
      obtain ⟨e,g,s,q,_⟩ := middle_iff.mp l
      have eq := wing_free h s q.symm
      subst e
      exact False.elim (a ⟨g,s⟩)
  obtain ⟨u,rfl,mu,fu⟩ := all x i
  obtain ⟨v,rfl,mv,fv⟩ := all y j
  obtain ⟨w,rfl,mw,fw⟩ := all z k
  exact congrArg Sum.inl (h.unique f u v w
    ⟨mu,mv,fun eq => n (congrArg Sum.inl eq),fu,fv⟩
    ⟨mu,mw,fun eq => m (congrArg Sum.inl eq),fu,fw⟩)

end Majority.Split


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {v w : V} {e f g : α} {W : Wiring V α} {S : α → V → Prop}
  {c : α → C} {b : (α → Prop) → C} {i : C}

def pull (B : Net V α) (W : Wiring V α) (b : (α → Prop) → C) (f : α) := b (bundle B W f)

def Clean (B : Net V α) (c : α → C) (v : V) := ∀ i, hits c (B.atV v).edges i ≤ 1

theorem clean_of_inj (h : System B W S) (m : v ∈ B.vs)
    (u : ∀ f ∈ (B.atV v).edges, ∀ g ∈ (B.atV v).edges, c f = c g → f = g) : Clean B c v := by
  intro i
  by_cases q : ∃ f ∈ (B.atV v).edges, c f = i
  · obtain ⟨f,a,rfl⟩ := q
    have t : off B c v f (c f) = 0 := by
      apply not_hit
      intro r
      obtain ⟨g,l,d⟩ := List.mem_map.mp r
      obtain ⟨p,n⟩ := erase_mem.mp l
      exact n (u g p f a d)
    rw [sys_count h m a,t]
    simp [bit]
  have z : i ∉ (B.atV v).edges.map c := fun r => q (List.mem_map.mp r)
  change count ((B.atV v).edges.map c) i ≤ 1
  rw [not_hit z]; decide

theorem clean_distinct (h : System B W S) (m : v ∈ B.vs) (a : f ∈ (B.atV v).edges)
    (t : g ∈ (B.atV v).edges) (n : f ≠ g) (u : Clean B c v) : c f ≠ c g := by
  intro eq
  have r := sys_count h m a c (c g)
  rw [show bit (c f == c g) = 1 by simp [bit,eq]] at r
  have q : c g ∈ (((eraseEdge B f).atV v).edges.map c) :=
    List.mem_map.mpr ⟨g,erase_mem.mpr ⟨t,Ne.symm n⟩,rfl⟩
  have l : 0 < off B c v f (c g) := tally_pos q
  have := u (c g)
  omega

theorem clean_off (h : System B W S) (m : v ∈ B.vs) (a : f ∈ (B.atV v).edges)
    (u : Clean B c v) (i : C) : off B c v f i ≤ 1 := by
  have := sys_count h m a c i
  have := u i
  omega

theorem proper_pull (h : System B W S) (q : Majority.Chain.Proper (Inc B W) b)
    (m : v ∈ B.vs) : Clean B (pull B W b) v := by
  apply clean_of_inj h m
  intro f a g t eq
  exact bundle_inj h m a t (q _ _ _ (.branch m a) (.branch m t) eq)

theorem proper_apart (h : System B W S) (q : Majority.Chain.Proper (Inc B W) b)
    (r : W .apart v f w g) : pull B W b f ≠ pull B W b g := by
  obtain ⟨m,a,n⟩ := h.inc _ _ _ _ _ r
  by_cases eq : v = w
  · subst w
    exact clean_distinct h m a (h.inc _ _ _ _ _ (h.rev _ _ _ _ _ r)).2.1 n (proper_pull h q m)
  have l : Wing W f g := ⟨v,w,r,eq⟩
  have t : Inc B W (bundle B W g) (.inr (hub f g)) := by
    rw [hub_rev]
    exact .middle (wing_rev h l)
  exact fun z => n (wing_free h l (q _ _ _ (.middle l) t z))

theorem equal_pull (h : System B W S) (r : Collapse B W v f w g) (b : (α → Prop) → C) :
    pull B W b f = pull B W b g :=
  congrArg b ((bundle_eq h).mpr (Or.inr ⟨v,w,r⟩))

theorem proper_seed (h : System B W S) (q : Majority.Chain.Proper (Inc B W) b) :
    Seed B W S (pull B W b) := by
  constructor
  · intro v m i
    have := proper_pull h q m i
    exact ⟨fun _ => this,fun _ => by omega⟩
  · intro f v w j i t
    have := clean_off h j.1 j.2.2.2.1 (proper_pull h q j.1) i
    omega
  · intro v f w g r
    obtain ⟨m,a,_⟩ := h.inc _ _ _ _ _ r
    by_cases d : (B.atV v).d = 3
    · exact Or.inl (equal_pull h (Or.inr ⟨r,Or.inl d⟩) b)
    have := h.range v m
    exact Or.inr (Or.inl ⟨by omega,clean_off h m a (proper_pull h q m) _⟩)
  · exact fun _ _ _ _ => proper_apart h q
  · exact fun _ _ _ _ r => equal_pull h (Or.inl r) b

theorem proper_assignment (h : System B W S) (q : Majority.Chain.Proper (Inc B W) b) :
    ∃ c, Assignment B W S c := seed h (proper_seed h q)

end Majority.Split


namespace Majority.Chain
open scoped Classical
variable {E V : Type} {I J : E → V → Prop} {e f : E} {x y : V} {c : E → C}

def Colourable (I : E → V → Prop) := ∃ c, Proper I c
def Without (I : E → V → Prop) (e : E) (f : E) (v : V) := I f v ∧ f ≠ e
def Supported (I : E → V → Prop) (L : List E) := ∀ e v, I e v → e ∈ L
def Bounded (I : E → V → Prop) :=
  ∀ v, ∃ L : List E, L.length ≤ 4 ∧ ∀ e, I e v → e ∈ L

structure Subedges (I J : E → V → Prop) : Prop where
  sub : ∀ e v, J e v → I e v
  whole : ∀ e v w, J e v → I e w → J e w

structure Critical (I : E → V → Prop) : Prop where
  bad : ¬ Colourable I
  erase : ∀ e v, I e v → Colourable (Without I e)

theorem sub_del (I : E → V → Prop) (e : E) : Subedges I (Without I e) :=
  ⟨fun _ _ m => m.1,fun _ _ _ a b => ⟨b,a.2⟩⟩

theorem sub_trans {K : E → V → Prop} (r : Subedges I J) (t : Subedges J K) :
    Subedges I K :=
  ⟨fun e v a => r.sub e v (t.sub e v a),
    fun e v w a b => t.whole e v w a (r.whole e v w (t.sub e v a) b)⟩

theorem sub_bound (r : Subedges I J) (h : Bounded I) : Bounded J := by
  intro v
  obtain ⟨L,m,q⟩ := h v
  exact ⟨L,m,fun e a => q e (r.sub e v a)⟩

theorem sub_ends (r : Subedges I J) (h : PairwiseEnds I) : PairwiseEnds J :=
  fun e x y z i j k => h e x y z (r.sub e x i) (r.sub e y j) (r.sub e z k)

theorem critical_aux (n : Nat) (L : List E) (sz : L.length ≤ n)
    (u : Supported I L) (q : ¬ Colourable I) : ∃ J, Subedges I J ∧ Critical J := by
  induction n generalizing I L with
  | zero =>
    apply False.elim
    apply q
    refine ⟨fun _ => 0,?_⟩
    intro v e f a _ _
    have := List.length_pos_of_mem (u e v a)
    omega
  | succ n ih =>
    by_cases t : ∀ e v, I e v → Colourable (Without I e)
    · exact ⟨I,⟨fun _ _ a => a,fun _ _ _ _ a => a⟩,q,t⟩
    obtain ⟨e,v,a,b⟩ : ∃ e v, I e v ∧ ¬ Colourable (Without I e) := by
      apply Classical.byContradiction
      intro r
      exact t (fun e v a => Classical.byContradiction (fun g => r ⟨e,v,a,g⟩))
    let M := L.filter (fun f => decide (f ≠ e))
    have l : M.length ≤ n := by
      have := Split.filter_shorter L e (u e v a)
      dsimp only [M]
      omega
    have s : Supported (Without I e) M := fun f w m =>
      List.mem_filter.mpr ⟨u f w m.1,decide_eq_true m.2⟩
    obtain ⟨K,r,k⟩ := ih M l s b
    exact ⟨K,sub_trans (sub_del I e) r,k⟩

theorem critical (L : List E) (u : Supported I L) (q : ¬ Colourable I) :
    ∃ J, Subedges I J ∧ Critical J := critical_aux L.length L (Nat.le_refl _) u q

theorem extend_edge (p : Proper (Without I e) c) (a : C)
    (free : ∀ v, I e v → Free (Without I e) c v a) : Colourable I := by
  refine ⟨fun f => if f = e then a else c f,?_⟩
  intro v f g i j r
  dsimp only at r
  split at r <;> split at r
  · exact ‹f = e›.trans (Eq.symm ‹g = e›)
  · subst f
    exact False.elim (free v i g ⟨j,by assumption⟩ r.symm)
  · subst g
    exact False.elim (free v j f ⟨i,by assumption⟩ r)
  · exact p v f g ⟨i,by assumption⟩ ⟨j,by assumption⟩ r

theorem blocked (k : Critical I) (p : PairwiseEnds I)
    (j : I e x) (t : I e y) (n : x ≠ y) : Blocked (Without I e) x y := by
  intro c d a u v
  apply k.bad
  apply extend_edge d a
  intro z l
  by_cases q : x = z
  · exact q ▸ u
  exact p e x y z j t l n q ▸ v

theorem free_short (L : List E) (sz : L.length ≤ 3) (cov : ∀ f, I f x → f ∈ L)
    (c : E → C) : ∃ a, Free I c x a := by
  apply Classical.byContradiction
  intro n
  have pos : ∀ i, 0 < Split.hits c L i := by
    intro i
    have r : ∃ f, I f x ∧ c f = i := Classical.byContradiction
      (fun z => n ⟨i,fun f m eq => z ⟨f,m,eq⟩⟩)
    obtain ⟨f,a,b⟩ := r
    have t : i ∈ L.map c := List.mem_map.mpr ⟨f,cov f a,b⟩
    exact Split.tally_pos t
  have r := Split.palette_sum L c
  have a := pos 0
  have b := pos 1
  have d := pos 2
  have g := pos 3
  omega

theorem free_deleted (h : Bounded I) (j : I e x) (c : E → C) :
    ∃ a, Free (Without I e) c x a := by
  obtain ⟨L,l,r⟩ := h x
  have t := Split.filter_shorter L e (r e j)
  exact free_short (L.filter fun f => decide (f ≠ e)) (by omega)
    (fun f m => List.mem_filter.mpr ⟨r f m.1,decide_eq_true m.2⟩) c

theorem other_end (k : Critical I) (h : Bounded I) (j : I e x) : ∃ y, I e y ∧ x ≠ y := by
  apply Classical.byContradiction
  intro n
  obtain ⟨c,d⟩ := k.erase e x j
  obtain ⟨a,u⟩ := free_deleted h j c
  apply k.bad
  apply extend_edge d a
  intro y m
  have eq : x = y := Classical.byContradiction (fun t => n ⟨y,m,t⟩)
  exact eq ▸ u

end Majority.Chain

namespace Majority.Split
open Majority.Chain
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop}

def allBundles (B : Net V α) (W : Wiring V α) :=
  B.vs.flatMap fun v => (B.atV v).edges.map (bundle B W)

theorem supported_inc (h : System B W S) : Supported (Inc B W) (allBundles B W) := by
  intro e v j
  cases j with
  | branch m a => exact List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,a,rfl⟩⟩
  | middle r =>
    obtain ⟨_,_,u,_⟩ := r
    obtain ⟨m,a,_⟩ := h.inc _ _ _ _ _ u
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,a,rfl⟩⟩

theorem hub_bound (B : Net V α) (W : Wiring V α) (Q : α → Prop) :
    ∃ L : List (α → Prop), L.length ≤ 2 ∧ ∀ e, Inc B W e (.inr Q) → e ∈ L := by
  by_cases r : ∃ e, Inc B W e (.inr Q)
  · obtain ⟨e,j⟩ := r
    obtain ⟨f,g,_,_,rfl⟩ := middle_iff.mp j
    refine ⟨[bundle B W f,bundle B W g],by simp,?_⟩
    intro i a
    obtain ⟨u,t,_,rfl,q⟩ := middle_iff.mp a
    have m : hub f g u := by rw [q]; exact Or.inl rfl
    rcases m with rfl|rfl <;> simp
  exact ⟨[],by simp,fun e a => (r ⟨e,a⟩).elim⟩

theorem bounded_inc (h : System B W S) : Bounded (Inc B W) := by
  intro v
  cases v with
  | inl v =>
    by_cases m : v ∈ B.vs
    · have r := (h.range v m).2
      refine ⟨(B.atV v).edges.map (bundle B W),?_,?_⟩
      · simpa [Cell.d,h.plainB v] using r
      intro e j
      obtain ⟨_,f,a,rfl⟩ := branch_iff.mp j
      exact List.mem_map.mpr ⟨f,a,rfl⟩
    exact ⟨[],by simp,fun _ j => (m (branch_iff.mp j).1).elim⟩
  | inr Q =>
    obtain ⟨L,l,r⟩ := hub_bound B W Q
    exact ⟨L,by omega,r⟩

theorem obstruction (h : System B W S) (bad : ¬ ∃ c, Seed B W S c) :
    ∃ J, Subedges (Inc B W) J ∧ Critical J ∧ PairwiseEnds J ∧ Bounded J := by
  have n : ¬ Colourable (Inc B W) := by
    rintro ⟨c,q⟩
    exact bad ⟨_,proper_seed h q⟩
  obtain ⟨J,u,r⟩ := critical _ (supported_inc h) n
  exact ⟨J,u,r,sub_ends u (inc_ends h),sub_bound u (bounded_inc h)⟩

end Majority.Split


namespace Majority.Chain
open scoped Classical
variable {E V : Type} {I J : E → V → Prop} {e f g : E} {x y z w : V}
  {c : E → C} {a b d : C} {n : Nat}

def AtMost (I : E → V → Prop) (x : V) (n : Nat) :=
  ∃ L : List E, L.length ≤ n ∧ ∀ e, I e x → e ∈ L
def Big (I : E → V → Prop) (x : V) := ¬ AtMost I x 3
def Simple (I : E → V → Prop) := ∀ e f x y, x ≠ y → I e x → I e y → I f x → I f y → e = f
def Next (I : E → V → Prop) (x y : V) := x ≠ y ∧ ∃ e, I e x ∧ I e y

theorem atMost_del (l : AtMost I x (n+1)) (j : I e x) : AtMost (Without I e) x n := by
  obtain ⟨L,u,s⟩ := l
  have t := Split.filter_shorter L e (s e j)
  exact ⟨L.filter (fun f => decide (f ≠ e)),by omega,
    fun f m => List.mem_filter.mpr ⟨s f m.1,decide_eq_true m.2⟩⟩

theorem free_avoiding (l : AtMost I x n) (L : List C) (sz : n + L.length ≤ 3) (c : E → C) :
    ∃ a, Free I c x a ∧ a ∉ L := by
  obtain ⟨A,u,q⟩ := l
  let M := A.map c ++ L
  have ml : M.length ≤ 3 := by simp only [M,List.length_append,List.length_map]; omega
  have miss : ∃ a, a ∉ M := by
    obtain ⟨i,r⟩ := free_short (I:=fun e (_ : Unit) => e ∈ M) (x:=()) M ml (fun _ m => m) id
    exact ⟨i,fun m => r i m rfl⟩
  obtain ⟨i,t⟩ := miss
  exact ⟨i,fun f a eq => t (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨f,q f a,eq⟩))),
    fun m => t (List.mem_append.mpr (Or.inr m))⟩

theorem big_full (t : Full (Without I e) c z) : Big I z := by
  rintro ⟨L,l,r⟩
  obtain ⟨i,m⟩ := free_short L l (fun f j => r f (show Without I e f z from j).1) c
  exact t i m

structure Spoke (I : E → V → Prop) (e : E) (x y : V) (c : E → C) (b : C)
    (f : E) (z : V) : Prop where
  left : Without I e f x
  right : Without I e f z
  zx : z ≠ x
  zy : z ≠ y
  colour : c f = b

structure Hole (I : E → V → Prop) (e : E) (x y : V) (c : E → C) (a : C) : Prop where
  minimal : Critical I
  bound : Bounded I
  ends : PairwiseEnds I
  simple : Simple I
  xy : x ≠ y
  left : I e x
  right : I e y
  proper : Proper (Without I e) c
  free : Free (Without I e) c x a

theorem hole_exists (k : Critical I) (h : Bounded I) (q : PairwiseEnds I) (s : Simple I)
    (n : x ≠ y) (i : I e x) (j : I e y) : ∃ c a, Hole I e x y c a := by
  obtain ⟨c,p⟩ := k.erase e x i
  obtain ⟨a,u⟩ := free_deleted h i c
  exact ⟨c,a,k,h,q,s,n,i,j,p,u⟩

theorem Hole.block (r : Hole I e x y c a) : Blocked (Without I e) x y :=
  blocked r.minimal r.ends r.left r.right r.xy

theorem Hole.spoke (r : Hole I e x y c a) (n : ¬ Free (Without I e) c x b) :
    ∃ f z, Spoke I e x y c b f z := by
  obtain ⟨f,m,t⟩ : ∃ f, Without I e f x ∧ c f = b :=
    Classical.byContradiction (fun u => n (fun f i eq => u ⟨f,i,eq⟩))
  obtain ⟨z,l,d⟩ := other_end r.minimal r.bound m.1
  have ne : z ≠ y := by
    intro eq; subst z
    exact m.2 (r.simple _ _ _ _ r.xy m.1 l r.left r.right)
  exact ⟨f,z,m,⟨l,m.2⟩,Ne.symm d,ne,t⟩

theorem Hole.fan (r : Hole I e x y c a) (t : Free (Without I e) c y b) :
    ∃ f z, Spoke I e x y c b f z :=
  r.spoke (fun u => r.block _ r.proper b u t)

theorem Spoke.next (s : Spoke I e x y c b f z) : Next I x z :=
  ⟨Ne.symm s.zx,f,s.left.1,s.right.1⟩

theorem diff_spokes (r : Hole I e x y c a) (s : Spoke I e x y c b f z)
    (t : Spoke I e x y c d g w) (n : b ≠ d) : z ≠ w := by
  intro eq; subst w
  have fg := r.simple f g x z s.next.1 s.left.1 s.right.1 t.left.1 t.right.1
  subst g
  exact n (s.colour.symm.trans t.colour)

theorem fan_step (r : Hole I e x y c a) (s : Spoke I e x y c b f z)
    (u : Free (Without I e) c y b) (t : Free (Without I e) c y d) (bd : b ≠ d)
    (l : ¬ Full (Without I e) c z) :
    ∃ g w m, Spoke I e x y c m g w ∧ m ≠ d ∧ Big I w := by
  obtain ⟨m,j⟩ : ∃ m, Free (Without I e) c z m :=
    Classical.byContradiction (fun n => l (fun i a => n ⟨i,a⟩))
  have p := sub_ends (sub_del I e) r.ends
  have v : Free (Without I e) c y (c f) := s.colour.symm ▸ u
  obtain ⟨mx,my⟩ := fan_disjoint r.proper p r.block r.xy s.zx s.zy s.left s.right r.free v j
  obtain ⟨g,w,q⟩ := r.spoke mx
  have nd : m ≠ d := by intro eq; subst m; contradiction
  have zf : Free (Without I e) c z (c g) := q.colour.symm ▸ j
  exact ⟨g,w,m,q,nd,big_full (fan_next_full r.proper p r.block r.xy s.zx s.zy q.zx q.zy
    s.left s.right q.left q.right r.free v zf t (by rw [s.colour]; exact bd))⟩

def TwoBig (I : E → V → Prop) (x : V) :=
  ∃ z w, Next I x z ∧ Next I x w ∧ z ≠ w ∧ Big I z ∧ Big I w

theorem two_fan (r : Hole I e x y c a) (l : AtMost I y 3) : TwoBig I x := by
  have t := atMost_del l r.right
  obtain ⟨b,v,_⟩ := free_avoiding t [] (by decide) c
  obtain ⟨d,u,n⟩ := free_avoiding t [b] (by simp) c
  have db : d ≠ b := by simpa using n
  obtain ⟨f,z,s⟩ := r.fan v
  obtain ⟨g,w,j⟩ := r.fan u
  have zw := diff_spokes r s j (Ne.symm db)
  have both := fan_two r.proper (sub_ends (sub_del I e) r.ends) r.block r.xy
    s.zx s.zy j.zx j.zy zw s.left s.right j.left j.right r.free
    (show Free (Without I e) c y (c f) from s.colour.symm ▸ v)
    (show Free (Without I e) c y (c g) from j.colour.symm ▸ u)
  by_cases zf : Full (Without I e) c z
  · by_cases wf : Full (Without I e) c w
    · exact ⟨z,w,s.next,j.next,zw,big_full zf,big_full wf⟩
    obtain ⟨_,_,_,q,ne,m⟩ := fan_step r j u v db wf
    exact ⟨_,z,q.next,s.next,diff_spokes r q s ne,m,big_full zf⟩
  obtain ⟨_,_,_,q,ne,m⟩ := fan_step r s v u (Ne.symm db) zf
  exact ⟨_,w,q.next,j.next,diff_spokes r q j ne,m,big_full (both.resolve_left zf)⟩

/-- At a vertex with four different neighbours, no three can be big. -/
def CoreLimit (I : E → V → Prop) :=
  ∀ x y z w u, Next I x y → Next I x z → Next I x w → Next I x u →
    z ≠ y → w ≠ y → u ≠ y → z ≠ w → z ≠ u → w ≠ u →
    Big I z → Big I w → Big I u → False

theorem third_big (r : Hole I e x y c a) (s : Spoke I e x y c b f z)
    (u : Free (Without I e) c y b) (t : Free (Without I e) c y d)
    {i : C} (j : Free (Without I e) c y i) (bd : b ≠ d) (bi : b ≠ i) (di : d ≠ i) :
    Big I z := by
  have ad : a ≠ d := by intro eq; subst d; exact r.block _ r.proper _ r.free t
  have ai : a ≠ i := by intro eq; subst i; exact r.block _ r.proper _ r.free j
  exact big_full (fan_three r.proper (sub_ends (sub_del I e) r.ends) r.block r.xy s.zx s.zy
    s.left s.right r.free (s.colour.symm ▸ u) (Or.inr t) (Or.inr j) ad ai di
    (by rw [s.colour]; exact bd) (by rw [s.colour]; exact bi))

theorem min_three (r : Hole I e x y c a) (h : CoreLimit I) : ¬ AtMost I y 2 := by
  intro l
  have t := atMost_del l r.right
  obtain ⟨b,v,_⟩ := free_avoiding t [] (by decide) c
  obtain ⟨d,u,n⟩ := free_avoiding t [b] (by simp) c
  obtain ⟨i,j,m⟩ := free_avoiding t [b,d] (by simp) c
  simp at n m
  obtain ⟨f,z,s⟩ := r.fan v
  obtain ⟨g,w,q⟩ := r.fan u
  obtain ⟨k,o,p⟩ := r.fan j
  exact h x y z w o ⟨r.xy,e,r.left,r.right⟩ s.next q.next p.next s.zy q.zy p.zy
    (diff_spokes r s q (Ne.symm n)) (diff_spokes r s p (Ne.symm m.1))
    (diff_spokes r q p (Ne.symm m.2))
    (third_big r s v u j (Ne.symm n) (Ne.symm m.1) (Ne.symm m.2))
    (third_big r q u v j n (Ne.symm m.2) (Ne.symm m.1))
    (third_big r p j v u m.1 m.2 (Ne.symm n))

theorem critical_degrees (k : Critical I) (h : Bounded I) (q : PairwiseEnds I) (s : Simple I)
    (lim : CoreLimit I) (m : I e x) : (¬ AtMost I x 2) ∧ TwoBig I x := by
  obtain ⟨y,j,n⟩ := other_end k h m
  obtain ⟨_,_,r⟩ := hole_exists k h q s (Ne.symm n) j m
  have low := min_three r lim
  refine ⟨low,?_⟩
  by_cases t : ∃ w, Next I x w ∧ AtMost I w 3
  · obtain ⟨w,⟨d,f,a,b⟩,l⟩ := t
    obtain ⟨_,_,u⟩ := hole_exists k h q s d a b
    exact two_fan u l
  have big : ∀ v, Next I x v → Big I v := fun v a l => t ⟨v,a,l⟩
  obtain ⟨f,i,ne⟩ : ∃ f, I f x ∧ f ≠ e := by
    apply Classical.byContradiction
    intro z
    apply low
    refine ⟨[e],by simp,?_⟩
    intro g a
    exact List.mem_singleton.mpr (Classical.byContradiction (fun u => z ⟨g,a,u⟩))
  obtain ⟨w,l,d⟩ := other_end k h i
  have yw : y ≠ w := by intro eq; subst w; exact ne (s _ _ _ _ n i l m j)
  have yx : Next I x y := ⟨n,e,m,j⟩
  have wx : Next I x w := ⟨d,f,i,l⟩
  exact ⟨y,w,yx,wx,yw,big y yx,big w wx⟩

end Majority.Chain


namespace Majority.Chain
open scoped Classical
variable {E V : Type} {I J : E → V → Prop} {e f g : E} {x y z w : V} {n : Nat}

theorem three_too_many (l : AtMost I x 2) (a : I e x) (b : I f x) (d : I g x)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) : False := by
  have t := atMost_del (atMost_del l a) (show Without I e f x from ⟨b,Ne.symm ef⟩)
  obtain ⟨L,u,s⟩ := t
  have := List.length_pos_of_mem (s g ⟨⟨d,Ne.symm eg⟩,Ne.symm fg⟩)
  omega

theorem distinct_edges (p : PairwiseEnds I) (a : I e x) (b : I e y)
    (d : I f x) (j : I f z) (u : x ≠ y) (v : x ≠ z) (n : y ≠ z) : e ≠ f := by
  intro eq; subst f
  exact n (p e x y z a b j u v)

theorem four_big (p : PairwiseEnds I) (a : Next I x y) (b : Next I x z) (d : Next I x w)
    {u : V} (t : Next I x u) (zy : z ≠ y) (wy : w ≠ y) (uy : u ≠ y)
    (zw : z ≠ w) (zu : z ≠ u) (wu : w ≠ u) : Big I x := by
  obtain ⟨n,e,i,j⟩ := a
  obtain ⟨r,f,k,l⟩ := b
  obtain ⟨s,g,m,o⟩ := d
  obtain ⟨q,h,v,c⟩ := t
  intro small
  exact three_too_many (atMost_del small i)
    ⟨k,distinct_edges p k l i j r n zy⟩ ⟨m,distinct_edges p m o i j s n wy⟩
    ⟨v,distinct_edges p v c i j q n uy⟩
    (distinct_edges p k l m o r s zw) (distinct_edges p k l v c r q zu)
    (distinct_edges p m o v c s q wu)

def SparseCore (I : E → V → Prop) :=
  ∀ x y z w, Big I x → Next I x y → Next I x z → Next I x w →
    y ≠ z → y ≠ w → z ≠ w → Big I y → Big I z → Big I w → False

theorem sub_small (r : Subedges I J) (t : AtMost I x n) : AtMost J x n := by
  obtain ⟨L,l,m⟩ := t
  exact ⟨L,l,fun f a => m f (r.sub f x a)⟩

theorem sub_next (r : Subedges I J) (t : Next J x y) : Next I x y := by
  obtain ⟨n,e,a,b⟩ := t
  exact ⟨n,e,r.sub e x a,r.sub e y b⟩

theorem limit_sub (p : PairwiseEnds I) (l : SparseCore I) (r : Subedges I J) : CoreLimit J := by
  intro x y z w u a b d t zy wy uy zw zu wu bz bw bu
  have bx := four_big p (sub_next r a) (sub_next r b) (sub_next r d) (sub_next r t)
    zy wy uy zw zu wu
  exact l x z w u bx (sub_next r b) (sub_next r d) (sub_next r t) zw zu wu
    (fun m => bz (sub_small r m)) (fun m => bw (sub_small r m)) (fun m => bu (sub_small r m))

theorem ambient_big (p : PairwiseEnds I) (h : Bounded I) (l : SparseCore I)
    (r : Subedges I J) (k : Critical J) (s : Simple J) (m : J e x) (a : Big I x) : Big J x := by
  have d := sub_bound r h
  have u := sub_ends r p
  have t := limit_sub p l r
  obtain ⟨y,_,⟨xy,f,j,b⟩,_,_,by',_⟩ := (critical_degrees k d u s t m).2
  obtain ⟨z,w,n,o,zw,bz,bw⟩ := (critical_degrees k d u s t b).2
  intro q
  have xz : x ≠ z := by intro eq; subst z; contradiction
  have xw : x ≠ w := by intro eq; subst w; contradiction
  exact l y x z w (fun z => by' (sub_small r z))
    (sub_next r ⟨Ne.symm xy,f,b,j⟩) (sub_next r n) (sub_next r o)
    xz xw zw a (fun z => bz (sub_small r z)) (fun z => bw (sub_small r z))

theorem saturated (p : PairwiseEnds I) (h : Bounded I) (l : SparseCore I)
    (r : Subedges I J) (k : Critical J) (s : Simple J) (m : J e x) (a : I f x) : J f x := by
  apply Classical.byContradiction
  intro n
  have del : ∀ i, J i x → Without I f i x :=
    fun i j => ⟨r.sub i x j,by intro eq; subst i; contradiction⟩
  have drop : ∀ t, AtMost I x (t+1) → AtMost J x t := by
    intro t q
    obtain ⟨L,b,c⟩ := atMost_del q a
    exact ⟨L,b,fun i j => c i (del i j)⟩
  have bx : Big I x := fun q =>
    (critical_degrees k (sub_bound r h) (sub_ends r p) s (limit_sub p l r) m).1 (drop 2 q)
  exact ambient_big p h l r k s m bx (drop 3 (h x))

end Majority.Chain

namespace Majority.Split
open Majority.Chain
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w : V} {f : α}

theorem small_branch (h : System B W S) (d : (B.atV v).d = 3) :
    AtMost (Inc B W) (.inl v) 3 := by
  refine ⟨(B.atV v).edges.map (bundle B W),?_,?_⟩
  · simp [Cell.d,h.plainB v] at d
    simp [d]
  intro e j
  obtain ⟨_,g,m,rfl⟩ := branch_iff.mp j
  exact List.mem_map.mpr ⟨g,m,rfl⟩

theorem big_branch (h : System B W S) {x : AuxNode V α} (b : Big (Inc B W) x) :
    ∃ v, x = .inl v ∧ v ∈ B.vs ∧ (B.atV v).d = 4 := by
  cases x with
  | inr Q =>
    obtain ⟨L,l,r⟩ := hub_bound B W Q
    exact False.elim (b ⟨L,by omega,r⟩)
  | inl v =>
    have m : v ∈ B.vs := by
      apply Classical.byContradiction
      intro q
      exact b ⟨[],by simp,fun _ j => (q (branch_iff.mp j).1).elim⟩
    have d := h.range v m
    have n : (B.atV v).d ≠ 3 := fun e => b (small_branch h e)
    exact ⟨v,rfl,m,by omega⟩

theorem low_direct (h : System B W S) (j : joins B f v w) (d : (B.atV w).d = 3)
    {x : AuxNode V α} {P : α → Prop}
    (m : Inc B W P (.inl v)) (a : Inc B W P x) (n : Sum.inl v ≠ x)
    (b : Big (Inc B W) x) : P ≠ bundle B W f := by
  intro eq; subst P
  have t := inc_ends h _ _ _ _ m a (.branch j.2.1 j.2.2.2.2) n
    (by intro r; exact j.2.2.1 (Sum.inl.inj r))
  subst x
  exact b (small_branch h d)

theorem sparse_inc (h : System B W S) : SparseCore (Inc B W) := by
  rintro x y z w bx ⟨xy,a,i,j⟩ ⟨xz,b,k,l⟩ ⟨xw,c,m,o⟩ yz yw zw by' bz bw
  obtain ⟨v,rfl,mv,d⟩ := big_branch h bx
  obtain ⟨f,g,u,t,fg,_,r,du,s,dt⟩ := h.two v mv d
  have nf : bundle B W g ≠ bundle B W f :=
    fun e => fg (bundle_inj h mv r.2.2.2.1 s.2.2.2.1 e.symm)
  have short : AtMost (Inc B W) (.inl v) 4 := bounded_inc h _
  have one := atMost_del short (Inc.branch mv r.2.2.2.1)
  have two := atMost_del one (show Without (Inc B W) (bundle B W f) (bundle B W g) (.inl v)
    from ⟨.branch mv s.2.2.2.1,nf⟩)
  have p := inc_ends h
  exact three_too_many two
    ⟨⟨i,low_direct h r du i j xy by'⟩,low_direct h s dt i j xy by'⟩
    ⟨⟨k,low_direct h r du k l xz bz⟩,low_direct h s dt k l xz bz⟩
    ⟨⟨m,low_direct h r du m o xw bw⟩,low_direct h s dt m o xw bw⟩
    (distinct_edges p i j k l xy xz yz) (distinct_edges p i j m o xy xw yw)
    (distinct_edges p k l m o xz xw zw)

theorem saturated_inc (h : System B W S) {J} (r : Subedges (Inc B W) J)
    (k : Critical J) (s : Simple J) {P Q x} (m : J P x) (a : Inc B W Q x) : J Q x :=
  saturated (inc_ends h) (bounded_inc h) (sparse_inc h) r k s m a

end Majority.Split


namespace Majority.Split
open Majority.Chain
abbrev Relation (V α : Type) := (α → Prop) → AuxNode V α → Prop
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w : V} {f g : α}
  {x y : AuxNode V α} {P Q : α → Prop} {J : Relation V α}

structure Island (B : Net V α) (W : Wiring V α) (J : Relation V α) : Prop where
  sub : Subedges (Inc B W) J
  crit : Critical J
  simple : Simple J

def Present (J : Relation V α) (v : V) := ∃ P, J P (.inl v)

theorem present_mem (u : Island B W J) (m : Present J v) : v ∈ B.vs := by
  obtain ⟨_,j⟩ := m
  exact (branch_iff.mp (u.sub.sub _ _ j)).1

theorem present_edge (h : System B W S) (u : Island B W J) (m : Present J v)
    (a : f ∈ (B.atV v).edges) : J (bundle B W f) (.inl v) := by
  obtain ⟨_,j⟩ := m
  exact saturated_inc h u.sub u.crit u.simple j (.branch (present_mem u ⟨_,j⟩) a)

theorem along_direct (h : System B W S) (u : Island B W J) (m : Present J v)
    (r : joins B f v w) : Present J w :=
  ⟨_,u.sub.whole _ _ _ (present_edge h u m r.2.2.2.1) (.branch r.2.1 r.2.2.2.2)⟩

theorem along_tie (h : System B W S) (u : Island B W J) (m : Present J v)
    (t : Collapse B W v f w g) : Present J w := by
  obtain ⟨_,r,_⟩ := collapse_wire t
  obtain ⟨_,a,_⟩ := h.inc _ _ _ _ _ r
  obtain ⟨n,b,_⟩ := h.inc _ _ _ _ _ (h.rev _ _ _ _ _ r)
  have e := present_edge h u m a
  rw [(bundle_eq h).mpr (Or.inr ⟨v,w,t⟩)] at e
  exact ⟨_,u.sub.whole _ _ _ e (.branch n b)⟩

theorem island_degrees (h : System B W S) (u : Island B W J) (m : J P x) :
    (¬ AtMost J x 2) ∧ TwoBig J x :=
  critical_degrees u.crit (sub_bound u.sub (bounded_inc h)) (sub_ends u.sub (inc_ends h))
    u.simple (limit_sub (inc_ends h) (sparse_inc h) u.sub) m

theorem no_wing (h : System B W S) (u : Island B W J) (m : Present J v)
    (r : W .apart v f w g) (n : v ≠ w) : False := by
  have t := present_edge h u m (h.inc _ _ _ _ _ r).2.1
  have q := u.sub.whole _ _ _ t (Inc.middle (show Wing W f g from ⟨v,w,r,n⟩))
  exact (island_degrees h u q).1 (sub_small u.sub (hub_bound B W _))

theorem island_big (h : System B W S) (u : Island B W J) (a : Big J x) :
    ∃ v, x = .inl v ∧ v ∈ B.vs ∧ (B.atV v).d = 4 :=
  big_branch h (fun q => a (sub_small u.sub q))

theorem two_links (h : System B W S) (u : Island B W J) (m : Present J v) :
    ∃ P Q x y, J P (.inl v) ∧ J Q (.inl v) ∧ J P x ∧ J Q y ∧
      Sum.inl v ≠ x ∧ Sum.inl v ≠ y ∧ P ≠ Q ∧ Big J x ∧ Big J y := by
  obtain ⟨_,j⟩ := m
  obtain ⟨x,y,⟨vx,P,a,b⟩,⟨vy,Q,d,e⟩,xy,bx,by'⟩ := (island_degrees h u j).2
  exact ⟨P,Q,x,y,a,d,b,e,vx,vy,
    distinct_edges (sub_ends u.sub (inc_ends h)) a b d e vx vy xy,bx,by'⟩

theorem only_temp (h : System B W S) (u : Island B W J) (m : Present J v)
    (r : W .temp v f w g) {z : V} {i j : α} (s : W .temp v i z j) : f = i := by
  obtain ⟨P,Q,x,y,p,q,a,b,vx,vy,pq,bx,by'⟩ := two_links h u m
  have t : ∀ {w f g R x}, W .temp v f w g → J R (.inl v) → J R x →
      Sum.inl v ≠ x → Big J x → R ≠ bundle B W f := by
    intro w f g R x l _ e n big eq
    subst R
    have d := (h.temp _ _ _ _ l).2.2.1
    have e' := u.sub.sub _ _ e
    have ex := (collapse_ends h (Or.inl l) e').resolve_left (Ne.symm n)
    subst x
    exact big (sub_small u.sub (small_branch h d))
  have small := sub_small u.sub (small_branch h (h.temp _ _ _ _ r).2.1)
  have af := (h.inc _ _ _ _ _ r).2.1
  have ai := (h.inc _ _ _ _ _ s).2.1
  by_cases eq : bundle B W i = bundle B W f
  · exact bundle_inj h (present_mem u m) af ai eq.symm
  exact False.elim (three_too_many (atMost_del small (present_edge h u m af))
    ⟨p,t r p a vx bx⟩ ⟨q,t r q b vy by'⟩ ⟨present_edge h u m ai,eq⟩ pq
    (t s p a vx bx) (t s q b vy by'))

theorem quiet_cubic (h : System B W S) (u : Island B W J) :
    ∃ v, Present J v ∧ (B.atV v).d = 3 ∧ Quiet S v := by
  obtain ⟨R,x,i⟩ : ∃ R x, J R x := Classical.byContradiction
    (fun n => u.crit.bad ⟨fun _ => 0,fun v e _ j _ _ => (n ⟨e,v,j⟩).elim⟩)
  obtain ⟨y,_,⟨_,P,_,j⟩,_,_,by',_⟩ := (island_degrees h u i).2
  obtain ⟨v,rfl,m,d⟩ := island_big h u by'
  obtain ⟨_,_,w,_,_,_,l,dw,_⟩ := h.two v m d
  have mw := along_direct h u ⟨P,j⟩ l
  by_cases a : ∃ f, S f w
  · obtain ⟨f,s⟩ := a
    obtain ⟨z,g,r⟩ := h.allowed f w s
    have mz := along_tie h u mw (Or.inl r)
    obtain ⟨_,_,dz,t⟩ := h.temp _ _ _ _ r
    have n := (t.resolve_right (fun k => k.2 s)).2
    refine ⟨z,mz,dz,?_⟩
    intro i q
    obtain ⟨_,_,b⟩ := h.allowed i z q
    have eq := only_temp h u mz b (h.rev _ _ _ _ _ r)
    subst i; contradiction
  exact ⟨w,mw,dw,fun f s => a ⟨f,s⟩⟩

theorem high_bundle (h : System B W S) (u : Island B W J)
    (a : (B.atV v).d = 4) (m : J (bundle B W f) (.inl v)) (t : J (bundle B W f) x)
    (n : Sum.inl v ≠ x) (bx : Big J x) (l : f ∈ (B.atV v).edges) :
    ∃ w, joins B f v w ∧ (B.atV w).d = 4 := by
  obtain ⟨w,rfl,mw,d⟩ := island_big h u bx
  obtain ⟨_,g,b,eq⟩ := branch_iff.mp (u.sub.sub _ _ t)
  have mv := present_mem u ⟨_,m⟩
  rcases (bundle_eq h).mp eq with e|e
  · subst g
    exact ⟨w,⟨mv,mw,fun z => n (congrArg Sum.inl z),l,b⟩,d⟩
  rcases tied_sites h e mv l mw b with r|⟨_,r⟩
  · have := (h.temp _ _ _ _ r).2.1; omega
  omega

theorem high_fill (h : System B W S) (u : Island B W J)
    (m : Present J v) (a : (B.atV v).d = 4)
    {z : V} (r : joins B f v w) (s : joins B g v z)
    (d : (B.atV w).d = 3) (t : (B.atV z).d = 3) (ne : f ≠ g)
    {e : α} (l : e ∈ (B.atV v).edges) :
    e = f ∨ e = g ∨ ∃ y, joins B e v y ∧ (B.atV y).d = 4 := by
  by_cases ef : e = f
  · exact Or.inl ef
  right
  by_cases eg : e = g
  · exact Or.inl eg
  right
  obtain ⟨P,Q,x,y,p,q,i,j,vx,vy,pq,bx,by'⟩ := two_links h u m
  have b := present_edge h u m l
  by_cases ep : bundle B W e = P
  · subst P; exact high_bundle h u a p i vx bx l
  by_cases eq : bundle B W e = Q
  · subst Q; exact high_bundle h u a q j vy by' l
  have mv := r.1
  have nf : bundle B W g ≠ bundle B W f :=
    fun z => ne (bundle_inj h mv r.2.2.2.1 s.2.2.2.1 z.symm)
  have one := atMost_del (show AtMost J (.inl v) 4 from sub_bound u.sub (bounded_inc h) _)
    (present_edge h u m r.2.2.2.1)
  have two := atMost_del one (show Without J (bundle B W f) (bundle B W g) (.inl v)
    from ⟨present_edge h u m s.2.2.2.1,nf⟩)
  have xh : Big (Inc B W) x := fun z => bx (sub_small u.sub z)
  have yh : Big (Inc B W) y := fun z => by' (sub_small u.sub z)
  exact False.elim (three_too_many two
    ⟨⟨p,low_direct h r d (u.sub.sub _ _ p) (u.sub.sub _ _ i) vx xh⟩,
      low_direct h s t (u.sub.sub _ _ p) (u.sub.sub _ _ i) vx xh⟩
    ⟨⟨q,low_direct h r d (u.sub.sub _ _ q) (u.sub.sub _ _ j) vy yh⟩,
      low_direct h s t (u.sub.sub _ _ q) (u.sub.sub _ _ j) vy yh⟩
    ⟨⟨b,fun z => ef (bundle_inj h mv l r.2.2.2.1 z)⟩,
      fun z => eg (bundle_inj h mv l s.2.2.2.1 z)⟩ pq (Ne.symm ep) (Ne.symm eq))

theorem all_direct (h : System B W S) (u : Island B W J)
    (m : Present J v) (a : (B.atV v).d = 4)
    {e : α} (l : e ∈ (B.atV v).edges) : ∃ w, joins B e v w := by
  obtain ⟨_,_,_,_,ne,_,r,d,s,t⟩ := h.two v (present_mem u m) a
  rcases high_fill h u m a r s d t ne l with rfl|rfl|⟨y,j,_⟩
  · exact ⟨_,r⟩
  · exact ⟨_,s⟩
  · exact ⟨y,j⟩

theorem high_unwired (h : System B W S) (u : Island B W J)
    (m : Present J v) (a : (B.atV v).d = 4) {k : Kind} (r : W k v f w g) : False := by
  obtain ⟨y,j⟩ := all_direct h u m a (h.inc _ _ _ _ _ r).2.1
  exact j.2.2.1 (h.single _ _ _ _ _ r y j.2.1 j.2.2.2.2).symm

structure Centre (B : Net V α) (S : α → V → Prop) (J : Relation V α)
    (v : V) (f : α) (w : V) (g : α) (z : V) : Prop where
  live : Present J v
  high : (B.atV v).d = 4
  first : joins B f v w
  second : joins B g v z
  low : (B.atV w).d = 3
  low' : (B.atV z).d = 3
  edges : f ≠ g
  vertices : w ≠ z
  quiet : Quiet S z

theorem centre_exists (h : System B W S) (u : Island B W J) :
    ∃ v f w g z, Centre B S J v f w g z := by
  obtain ⟨z,m,d,q⟩ := quiet_cubic h u
  obtain ⟨P,_,x,_,i,_,j,_,n,_,_,bx,_⟩ := two_links h u m
  obtain ⟨v,rfl,mv,a⟩ := island_big h u bx
  obtain ⟨_,e,t,rfl⟩ := branch_iff.mp (u.sub.sub _ _ j)
  have lv : Present J v := ⟨_,j⟩
  obtain ⟨f,g,w,y,fg,wy,r,dw,s,dy⟩ := h.two v mv a
  have other : ∀ l, joins B e v l → z = l := by
    intro l b
    have eq := inc_ends h _ _ _ _ (u.sub.sub _ _ j) (u.sub.sub _ _ i)
      (.branch b.2.1 b.2.2.2.2) (Ne.symm n) (fun eq => b.2.2.1 (Sum.inl.inj eq))
    exact Sum.inl.inj eq
  rcases high_fill h u lv a r s dw dy fg t with eq|eq|⟨l,b,dl⟩
  · subst e
    have := other _ r
    subst w
    exact ⟨v,g,y,f,z,lv,a,s,r,dy,d,Ne.symm fg,Ne.symm wy,q⟩
  · subst e
    have := other _ s
    subst y
    exact ⟨v,f,w,g,z,lv,a,r,s,dw,d,fg,wy,q⟩
  have := other _ b
  subst l
  omega

end Majority.Split


namespace Majority.Split
open Majority.Chain
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z x : V} {f g e : α}
  {P Q : α → Prop} {J : Relation V α} {c : α → C}

theorem shared_bundle (h : System B W S) (r : joins B f v w)
    (q : bundle B W e = bundle B W f) : e = f := by
  rcases (bundle_eq h).mp q.symm with eq|⟨_,_,t⟩
  · exact eq.symm
  obtain ⟨_,l,_⟩ := collapse_wire t
  exact False.elim (r.2.2.1 ((h.single _ _ _ _ _ l v r.1 r.2.2.2.1).trans
    (h.single _ _ _ _ _ l w r.2.1 r.2.2.2.2).symm))

theorem defect_pick (h : System B W S) (u : Island B W J)
    (t : Centre B S J v f w g z) :
    ∃ b i, Proper (Without J (bundle B W f)) b ∧
    Free (Without J (bundle B W f)) b (.inl w) i ∧
    (b (bundle B W g) = i ∨ Free (Without J (bundle B W f)) b (.inl z) i) := by
  have a := present_edge h u t.live t.first.2.2.2.1
  have j := present_edge h u (along_direct h u t.live t.first) t.first.2.2.2.2
  have k := present_edge h u t.live t.second.2.2.2.1
  have l := present_edge h u (along_direct h u t.live t.second) t.second.2.2.2.2
  have p := sub_ends u.sub (inc_ends h)
  have n : Sum.inl (β:=α → Prop) v ≠ .inl w := fun eq => t.first.2.2.1 (Sum.inl.inj eq)
  have ge : bundle B W g ≠ bundle B W f := fun eq => t.edges (shared_bundle h t.first eq).symm
  obtain ⟨b,r⟩ := u.crit.erase _ _ a
  obtain ⟨i,fr⟩ := free_deleted (sub_bound u.sub (bounded_inc h)) a b
  have sm := atMost_del (sub_small u.sub (small_branch h t.low)) j
  obtain ⟨d,y,_⟩ := free_avoiding sm [] (by decide) b
  obtain ⟨o,q,ne⟩ := free_avoiding sm [d] (by simp) b
  have zz : AtMost (Without J (bundle B W f)) (.inl z) 3 :=
    sub_small (sub_del _ _) (sub_small u.sub (small_branch h t.low'))
  obtain ⟨m,s,_⟩ := free_avoiding zz [] (by decide) b
  exact one_repeat r (sub_ends (sub_del _ _) p) (blocked u.crit p a j n) n
    (fun eq => t.second.2.2.1 (Sum.inl.inj eq.symm))
    (fun eq => t.vertices (Sum.inl.inj eq.symm)) ⟨k,ge⟩ ⟨l,ge⟩ fr y q
    (Ne.symm (by simpa using ne)) s

structure Defect (B : Net V α) (W : Wiring V α) (J : Relation V α)
    (v : V) (f g : α) (z : V) (c : α → C) : Prop where
  others : ∀ x, Present J x → x ≠ v → Clean B c x
  centre : ∀ i, off B c v f i ≤ 1
  shield : c g = c f ∨ Missing B c z (c f)
  tied : ∀ a i b j, Collapse B W a i b j → c i = c j

theorem off_inj (h : System B W S) (m : v ∈ B.vs)
    (t : ∀ e ∈ (B.atV v).edges, e ≠ f → ∀ g ∈ (B.atV v).edges, g ≠ f → c e = c g → e = g)
    (i : C) : off B c v f i ≤ 1 := by
  let L := ((eraseEdge B f).atV v).edges
  by_cases q : ∃ e ∈ L, c e = i
  · obtain ⟨e,a,rfl⟩ := q
    obtain ⟨r,n⟩ := erase_mem.mp a
    have d := remove_one L e (fun g => c g == c e)
    have z : tally (L.filter (fun g => g != e)) (fun g => c g == c e) = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro g j eq
      obtain ⟨l,k⟩ := List.mem_filter.mp j
      obtain ⟨u,b⟩ := erase_mem.mp l
      exact (bne_iff_ne.mp k) (t g u b e r n (eq_of_beq eq))
    have cap := remove_one (B.atV v).edges f (fun g => g == e)
    rw [h.once v m e r,show bit (f == e) = 0 by simp [bit,Ne.symm n],Nat.zero_mul] at cap
    change tally L (fun g => g == e) + _ = 1 at cap
    rw [z,show bit (c e == c e) = 1 by simp [bit]] at d
    change hits c L (c e) ≤ 1
    rw [hits_filter]
    omega
  have d : i ∉ L.map c := fun j => q (List.mem_map.mp j)
  change count (L.map c) i ≤ 1
  rw [not_hit d]; decide

theorem defect_exists (h : System B W S) (u : Island B W J)
    (t : Centre B S J v f w g z) : ∃ c, Defect B W J v f g z c := by
  obtain ⟨b,i,p,free,guard⟩ := defect_pick h u t
  let c := colourAt (e:=f) (pull B W b) i
  have cf : c f = i := if_pos rfl
  have val : ∀ a, a ≠ f → c a = b (bundle B W a) := fun _ n => if_neg n
  have del : ∀ x, Present J x → ∀ e ∈ (B.atV x).edges, e ≠ f →
      Without J (bundle B W f) (bundle B W e) (.inl x) :=
    fun _ m _ a n => ⟨present_edge h u m a,fun eq => n (shared_bundle h t.first eq)⟩
  have inj : ∀ x, Present J x → ∀ e ∈ (B.atV x).edges, e ≠ f →
      ∀ g ∈ (B.atV x).edges, g ≠ f → c e = c g → e = g := by
    intro x m e a n g l r q
    rw [val e n,val g r] at q
    exact bundle_inj h (present_mem u m) a l (p _ _ _ (del x m e a n) (del x m g l r) q)
  have other : ∀ x, Present J x → x ≠ v → f ∈ (B.atV x).edges → x = w := by
    intro x m n a
    exact h.unique f v x w ⟨t.first.1,present_mem u m,Ne.symm n,t.first.2.2.2.1,a⟩ t.first
  refine ⟨c,?_,off_inj h t.first.1 (inj v t.live),?_,?_⟩
  · intro x m n
    apply clean_of_inj h (present_mem u m)
    intro e a g l q
    by_cases ef : e = f
    · subst e
      have := other x m n a
      subst x
      by_cases gf : g = f
      · exact gf.symm
      rw [cf,val g gf] at q
      exact False.elim (free _ (del w m g l gf) q.symm)
    by_cases gf : g = f
    · subst g
      have := other x m n l
      subst x
      rw [cf,val e ef] at q
      exact False.elim (free _ (del w m e a ef) q)
    exact inj x m e a ef g l gf q
  · rw [cf,val g (Ne.symm t.edges)]
    rcases guard with eq|q
    · exact Or.inl eq
    right
    apply not_hit
    intro j
    obtain ⟨a,l,d⟩ := List.mem_map.mp j
    have m := along_direct h u t.live t.second
    have n : a ≠ f := by
      intro eq; subst a
      exact t.vertices (other z m (Ne.symm t.second.2.2.1) l).symm
    rw [val a n] at d
    exact q _ (del z m a l n) d
  · intro a l d j r
    have q := (bundle_eq h).mpr (Or.inr (show Tie B W l j from ⟨a,d,r⟩))
    by_cases n : j = f
    · subst j
      rw [shared_bundle h t.first q]
    have ne : l ≠ f := by
      intro eq; subst l
      exact n (shared_bundle h t.first q.symm)
    rw [val l ne,val j n,q]

end Majority.Split


namespace Majority.Split
open Majority.Chain
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z x y : V} {f g e : α}
  {J : Relation V α} {c : α → C} {k : Kind}

structure OnSet (B : Net V α) (W : Wiring V α) (S : α → V → Prop)
    (A : V → Prop) (c : α → C) : Prop where
  cap : ∀ v ∈ B.vs, A v → ∀ i, ((B.atV v).d = 3 → hits c (B.atV v).edges i ≤ 1) ∧
                   ((B.atV v).d = 4 → hits c (B.atV v).edges i ≤ 2)
  defend : ∀ f v w, joins B f v w → A v → ∀ i, off B c v f i = 2 →
    ((B.atV w).d = 4 ∧ off B c w f i ≤ 1) ∨ ProtectedAt B S c w f i
  mark : ∀ v f w g, W .mark v f w g → A v → c f = c g ∨
    ((B.atV v).d = 4 ∧ off B c v f (c g) ≤ 1) ∨ ProtectedAt B S c v f (c g)
  apart : ∀ v f w g, W .apart v f w g → A v → c f ≠ c g
  temp : ∀ v f w g, W .temp v f w g → A v → c f = c g

theorem along_wire (h : System B W S) (u : Island B W J) (m : Present J v)
    (r : W k v f w g) : Present J w := by
  cases k with
  | temp => exact along_tie h u m (Or.inl r)
  | mark =>
    have d := h.range _ (present_mem u m)
    have n : (B.atV v).d ≠ 4 := fun t => high_unwired h u m t r
    exact along_tie h u m (Or.inr ⟨r,Or.inl (by omega)⟩)
  | apart =>
    by_cases n : v = w
    · exact n ▸ m
    exact False.elim (no_wing h u m r n)

theorem island_apart (h : System B W S) (u : Island B W J) (m : Present J v)
    (r : W .apart v f w g) : False := by
  rcases h.apart _ _ _ _ r with t|t
  · exact high_unwired h u m t r
  exact high_unwired h u (along_wire h u m r) t (h.rev _ _ _ _ _ r)

theorem defect_cap (h : System B W S) (t : Centre B S J v f w g z)
    (a : Defect B W J v f g z c) (i : C) : hits c (B.atV v).edges i ≤ 2 := by
  rw [sys_count h t.first.1 t.first.2.2.2.1]
  have := a.centre i
  unfold bit
  split <;> omega

theorem defect_guard (h : System B W S) (u : Island B W J)
    (t : Centre B S J v f w g z) (a : Defect B W J v f g z c)
    (j : joins B e v y) (i : C) (r : off B c v e i = 2) :
    ((B.atV y).d = 4 ∧ off B c y e i ≤ 1) ∨ ProtectedAt B S c y e i := by
  have b := sys_count h j.1 j.2.2.2.1 c i
  have d := sys_count h t.first.1 t.first.2.2.2.1 c i
  have p := a.centre i
  have eq : c f = i := by
    by_cases l : c f = i
    · exact l
    rw [show bit (c f == i) = 0 by simp [bit,l]] at d
    omega
  have ne : c e ≠ i := by
    intro l
    rw [show bit (c e == i) = 1 by simp [bit,l]] at b
    have := defect_cap h t a i
    omega
  rcases high_fill h u t.live t.high t.first t.second t.low t.low' t.edges j.2.2.2.1 with m|m|⟨b,k,l⟩
  · subst e; contradiction
  · subst e
    have yq := h.unique _ _ _ _ j t.second
    subst y
    rcases a.shield with q|q
    · exact False.elim (ne (q.trans eq))
    refine Or.inr (Or.inl ⟨t.quiet,?_⟩)
    unfold Missing at q
    rw [eq,sys_count h j.2.1 j.2.2.2.2] at q
    omega
  have yb := h.unique _ _ _ _ j k
  subst b
  exact Or.inl ⟨l,clean_off h j.2.1 j.2.2.2.2
    (a.others y (along_direct h u t.live j) (Ne.symm j.2.2.1)) i⟩

theorem island_seed (h : System B W S) (u : Island B W J) :
    ∃ c, OnSet B W S (Present J) c := by
  obtain ⟨v,f,w,g,z,t⟩ := centre_exists h u
  obtain ⟨c,a⟩ := defect_exists h u t
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · intro x _ m i
    by_cases n : x = v
    · subst x
      exact ⟨fun _ => by have := t.high; omega,fun _ => defect_cap h t a i⟩
    have := a.others x m n i
    omega
  · intro e x y j m i r
    by_cases n : x = v
    · subst x; exact defect_guard h u t a j i r
    have := clean_off h j.1 j.2.2.2.1 (a.others x m n) i
    omega
  · intro x e y l r m
    have d := h.range _ (present_mem u m)
    have n : (B.atV x).d ≠ 4 := fun q => high_unwired h u m q r
    exact Or.inl (a.tied _ _ _ _ (Or.inr ⟨r,Or.inl (by omega)⟩))
  · exact fun _ _ _ _ r m => (island_apart h u m r).elim
  · exact fun _ _ _ _ r _ => a.tied _ _ _ _ (Or.inl r)

end Majority.Split


namespace Majority.Split
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w : V} {f g : α}
  {J : Relation V α} {c : α → C} {k : Kind} {A : V → Prop}

structure Closed (B : Net V α) (W : Wiring V α) (A : V → Prop) : Prop where
  direct : ∀ f v w, joins B f v w → A v → A w
  wire : ∀ k v f w g, W k v f w g → A v → A w

theorem closed_island (h : System B W S) (u : Island B W J) : Closed B W (Present J) :=
  ⟨fun _ _ _ j m => along_direct h u m j,fun _ _ _ _ _ r m => along_wire h u m r⟩

theorem Closed.compl (r : Closed B W A) (h : System B W S) :
    Closed B W (fun v => ¬ A v) :=
  ⟨fun _ _ _ j n m => n (r.direct _ _ _ (flip_join j) m),
   fun _ _ _ _ _ t n m => n (r.wire _ _ _ _ _ (h.rev _ _ _ _ _ t) m)⟩

noncomputable def slice (B : Net V α) (A : V → Prop) : Net V α :=
  ⟨B.vs.filter (fun v => decide (A v)),B.atV⟩

def partW (W : Wiring V α) (A : V → Prop) : Wiring V α :=
  fun k v f w g => W k v f w g ∧ A v

def partS (S : α → V → Prop) (A : V → Prop) := fun f v => S f v ∧ A v

theorem slice_mem : v ∈ (slice B A).vs ↔ v ∈ B.vs ∧ A v := by
  simp [slice,List.mem_filter]

theorem unjoin (j : joins (slice B A) f v w) : joins B f v w :=
  ⟨(slice_mem.mp j.1).1,(slice_mem.mp j.2.1).1,j.2.2⟩

theorem rejoin_slice (r : Closed B W A) (j : joins B f v w) (a : A v) :
    joins (slice B A) f v w :=
  ⟨slice_mem.mpr ⟨j.1,a⟩,slice_mem.mpr ⟨j.2.1,r.direct _ _ _ j a⟩,j.2.2⟩

theorem slice_system (h : System B W S) (r : Closed B W A) :
    System (slice B A) (partW W A) (partS S A) := by
  constructor
  · exact h.plainB
  · exact fun v m => h.range v (slice_mem.mp m).1
  · exact fun v m => h.once v (slice_mem.mp m).1
  · exact fun _ _ _ _ i j => h.unique _ _ _ _ (unjoin i) (unjoin j)
  · exact fun _ _ _ _ i j => h.simple _ _ _ _ (unjoin i) (unjoin j)
  · intro v m d
    obtain ⟨n,a⟩ := slice_mem.mp m
    obtain ⟨f,g,x,y,l,t,i,u,j,q⟩ := h.two v n d
    exact ⟨f,g,x,y,l,t,rejoin_slice r i a,u,rejoin_slice r j a,q⟩
  · exact fun _ _ _ _ _ t => ⟨h.rev _ _ _ _ _ t.1,r.wire _ _ _ _ _ t.1 t.2⟩
  · intro k v f w g t
    obtain ⟨m,a,n⟩ := h.inc _ _ _ _ _ t.1
    exact ⟨slice_mem.mpr ⟨m,t.2⟩,a,n⟩
  · exact fun _ _ _ _ _ t u m => h.single _ _ _ _ _ t.1 u (slice_mem.mp m).1
  · exact fun _ _ _ _ _ _ _ _ i j => h.det _ _ _ _ _ _ _ _ i.1 j.1
  · exact fun _ _ _ _ t => h.loopless _ _ _ _ t.1
  · exact fun _ _ _ _ t => h.apart _ _ _ _ t.1
  · intro v f w g t
    obtain ⟨n,d,b,l⟩ := h.temp _ _ _ _ t.1
    refine ⟨n,d,b,?_⟩
    rcases l with ⟨a,q⟩|⟨a,q⟩
    · exact Or.inl ⟨⟨a,t.2⟩,fun i => q i.1⟩
    exact Or.inr ⟨⟨a,r.wire _ _ _ _ _ t.1 t.2⟩,fun i => q i.1⟩
  · intro f v s
    obtain ⟨w,g,t⟩ := h.allowed f v s.1
    exact ⟨w,g,t,s.2⟩
  · exact fun _ _ _ a b => h.inject _ _ _ a.1 b.1

theorem lift_protected {i : C} (m : A v)
    (p : ProtectedAt (slice B A) (partS S A) c v f i) : ProtectedAt B S c v f i := by
  rcases p with ⟨q,t⟩|⟨e,a,b⟩
  · exact Or.inl ⟨fun g j => q g ⟨j,m⟩,t⟩
  exact Or.inr ⟨e,a.1,b⟩

theorem slice_seed (r : Closed B W A)
    (s : Seed (slice B A) (partW W A) (partS S A) c) : OnSet B W S A c := by
  constructor
  · exact fun v m a => s.cap v (slice_mem.mpr ⟨m,a⟩)
  · intro f v w j a i t
    rcases s.defend f v w (rejoin_slice r j a) i t with d|d
    · exact Or.inl d
    exact Or.inr (lift_protected (r.direct _ _ _ j a) d)
  · intro v f w g l a
    rcases s.mark v f w g ⟨l,a⟩ with d|d|d
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
    exact Or.inr (Or.inr (lift_protected a d))
  · exact fun _ _ _ _ l a => s.apart _ _ _ _ ⟨l,a⟩
  · exact fun _ _ _ _ l a => s.temp _ _ _ _ ⟨l,a⟩

variable {b : α → C}

theorem protect_same (h : System B W S) {i : C} (m : Same B b c v)
    (q : ProtectedAt B S c v f i) : ProtectedAt B S b v f i := by
  rcases q with ⟨a,d⟩|⟨g,s,t⟩
  · exact Or.inl ⟨a,(off_agree i (fun g j _ => m g j)).trans d⟩
  exact Or.inr ⟨g,s,(m g (selected_site h s).2.1).trans t⟩

theorem on_same (h : System B W S) (r : Closed B W A) (q : OnSet B W S A c)
    (keep : ∀ v ∈ B.vs, A v → Same B b c v) : OnSet B W S A b := by
  constructor
  · intro v m a i
    rw [star_hits (keep v m a)]
    exact q.cap v m a i
  · intro f v w j a i t
    have u := keep v j.1 a
    have z := keep w j.2.1 (r.direct _ _ _ j a)
    rw [off_agree i (fun g d _ => u g d)] at t
    rcases q.defend f v w j a i t with d|d
    · rw [off_agree i (fun g l _ => z g l)]
      exact Or.inl d
    exact Or.inr (protect_same h z d)
  · intro v f w g s a
    obtain ⟨m,l,_⟩ := h.inc _ _ _ _ _ s
    obtain ⟨n,d,_⟩ := h.inc _ _ _ _ _ (h.rev _ _ _ _ _ s)
    have u := keep v m a
    rw [u f l,keep w n (r.wire _ _ _ _ _ s a) g d]
    rcases q.mark v f w g s a with t|t|t
    · exact Or.inl t
    · rw [off_agree (c g) (fun e p _ => u e p)]
      exact Or.inr (Or.inl t)
    exact Or.inr (Or.inr (protect_same h u t))
  · intro v f w g s a
    obtain ⟨m,l,_⟩ := h.inc _ _ _ _ _ s
    obtain ⟨n,d,_⟩ := h.inc _ _ _ _ _ (h.rev _ _ _ _ _ s)
    rw [keep v m a f l,keep w n (r.wire _ _ _ _ _ s a) g d]
    exact q.apart _ _ _ _ s a
  · intro v f w g s a
    obtain ⟨m,l,_⟩ := h.inc _ _ _ _ _ s
    obtain ⟨n,d,_⟩ := h.inc _ _ _ _ _ (h.rev _ _ _ _ _ s)
    rw [keep v m a f l,keep w n (r.wire _ _ _ _ _ s a) g d]
    exact q.temp _ _ _ _ s a

theorem combine (h : System B W S) (r : Closed B W A) (u : OnSet B W S A c)
    (t : OnSet B W S (fun v => ¬ A v) b) : ∃ d, Seed B W S d := by
  let d := fun e => if ∃ v ∈ B.vs, A v ∧ e ∈ (B.atV v).edges then c e else b e
  have l : OnSet B W S A d := on_same h r u
    (fun v m a e j => if_pos ⟨v,m,a,j⟩)
  have z : OnSet B W S (fun v => ¬ A v) d := by
    apply on_same h (r.compl h) t
    intro v m n e j
    apply if_neg
    rintro ⟨w,p,a,i⟩
    by_cases eq : w = v
    · subst w; contradiction
    exact n (r.direct e w v ⟨p,m,eq,i,j⟩ a)
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · intro v m
    by_cases a : A v
    · exact l.cap v m a
    exact z.cap v m a
  · intro f v w j
    by_cases a : A v
    · exact l.defend f v w j a
    exact z.defend f v w j a
  · intro v f w g j
    by_cases a : A v
    · exact l.mark _ _ _ _ j a
    exact z.mark _ _ _ _ j a
  · intro v f w g j
    by_cases a : A v
    · exact l.apart _ _ _ _ j a
    exact z.apart _ _ _ _ j a
  · intro v f w g j
    by_cases a : A v
    · exact l.temp _ _ _ _ j a
    exact z.temp _ _ _ _ j a

theorem slice_shrink (m : v ∈ B.vs) (a : ¬ A v) :
    (slice B A).vs.length < B.vs.length := by
  change (B.vs.filter (fun v => decide (A v))).length < B.vs.length
  generalize B.vs = L at m ⊢
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · rename_i h
      have n : v ≠ x := by intro eq; subst x; exact a (of_decide_eq_true h)
      rw [List.length_cons]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp m).resolve_left n))
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

end Majority.Split


namespace Majority.Split
open Majority.Chain
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {J : Relation V α}

def SimpleParts (B : Net V α) (W : Wiring V α) :=
  ∀ J, Subedges (Inc B W) J → Simple J → Colourable J

theorem no_island (h : System B W S) (n : ¬ ∃ J, Island B W J) : SimpleParts B W := by
  intro J r s
  apply Classical.byContradiction
  intro bad
  have cov : Supported J (allBundles B W) := fun e v a => supported_inc h e v (r.sub e v a)
  obtain ⟨K,q,k⟩ := critical _ cov bad
  exact n ⟨K,sub_trans r q,k,fun e f x y l i j a b =>
    s e f x y l (q.sub e x i) (q.sub e y j) (q.sub f x a) (q.sub f y b)⟩

def ParallelGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (B : Net V α) (W : Wiring V α) (S : α → V → Prop), System B W S →
      SimpleParts B W → ∃ c, Seed B W S c

theorem remove_islands (core : ParallelGoal) (n : Nat) (h : System B W S)
    (size : B.vs.length ≤ n) : ∃ c, Seed B W S c := by
  induction n generalizing B W S with
  | zero =>
    apply core V α B W S h
    apply no_island h
    rintro ⟨J,u⟩
    obtain ⟨v,m,_⟩ := quiet_cubic h u
    have := List.length_pos_of_mem (present_mem u m)
    omega
  | succ n ih =>
    by_cases q : ∃ J, Island B W J
    · obtain ⟨J,u⟩ := q
      obtain ⟨v,m,_⟩ := quiet_cubic h u
      have r := closed_island h u
      have d := r.compl h
      have small := slice_shrink (A:=fun x => ¬ Present J x) (present_mem u m) (fun l => l m)
      obtain ⟨b,t⟩ := ih (slice_system h d) (by omega)
      obtain ⟨c,l⟩ := island_seed h u
      exact combine h r l (slice_seed d t)
    exact core V α B W S h (no_island h q)

theorem of_parallel (core : ParallelGoal) : Conjecture14 := by
  apply of_seed
  intro V α _ _ _ _ B W S h
  exact remove_islands core B.vs.length h (Nat.le_refl _)

end Majority.Split


namespace Majority.Chain
variable {E V : Type} {I : E → V → Prop} {e f : E} {x y : V}

structure Double (I : E → V → Prop) (e f : E) (x y : V) : Prop where
  diff : e ≠ f
  ne : x ≠ y
  ex : I e x
  ey : I e y
  fx : I f x
  fy : I f y

theorem Double.rev (r : Double I e f x y) : Double I e f y x :=
  ⟨r.diff,Ne.symm r.ne,r.ey,r.ex,r.fy,r.fx⟩

theorem nonsimple (s : ¬ Simple I) : ∃ e f x y, Double I e f x y := by
  apply Classical.byContradiction
  intro t
  exact s (fun e f x y n i j a b => Classical.byContradiction
    (fun q => t ⟨e,f,x,y,q,n,i,j,a,b⟩))

theorem parallel_spoke (k : Critical I) (h : Bounded I) (q : PairwiseEnds I)
    (r : Double I e f x y) {c : E → C} (p : Proper (Without I e) c)
    {b : C} (v : Free (Without I e) c y b) :
    ∃ g z, Spoke I e x y c b g z ∧ g ≠ f := by
  have n : ¬ Free (Without I e) c x b :=
    fun m => blocked k q r.ex r.ey r.ne _ p b m v
  obtain ⟨g,i,t⟩ : ∃ g, Without I e g x ∧ c g = b :=
    Classical.byContradiction (fun u => n (fun g j eq => u ⟨g,j,eq⟩))
  obtain ⟨z,l,d⟩ := other_end k h i.1
  have zy : z ≠ y := by intro eq; subst z; exact v g ⟨l,i.2⟩ t
  have gf : g ≠ f := by intro eq; subst g; exact v f ⟨r.fy,Ne.symm r.diff⟩ t
  exact ⟨g,z,⟨i,⟨l,i.2⟩,Ne.symm d,zy,t⟩,gf⟩

/-- A critical double from a low vertex forces two further edges at the other
endpoint. They either form a second double or one leads to a big vertex. -/
theorem critical_double (k : Critical I) (h : Bounded I) (q : PairwiseEnds I)
    (r : Double I e f x y) (l : AtMost I y 3) :
    Big I x ∧ ∃ g j z w, I g x ∧ I g z ∧ I j x ∧ I j w ∧
      g ≠ e ∧ g ≠ f ∧ j ≠ e ∧ j ≠ f ∧ g ≠ j ∧
      z ≠ x ∧ w ≠ x ∧ z ≠ y ∧ w ≠ y ∧ (z = w ∨ Big I z ∨ Big I w) := by
  obtain ⟨c,p⟩ := k.erase e x r.ex
  obtain ⟨a,u⟩ := free_deleted h r.ex c
  have t := atMost_del l r.ey
  obtain ⟨b,v,_⟩ := free_avoiding t [] (by decide) c
  obtain ⟨d,o,n⟩ := free_avoiding t [b] (by simp) c
  have db : d ≠ b := by simpa using n
  obtain ⟨g,z,s,gf⟩ := parallel_spoke k h q r p v
  obtain ⟨j,w,m,jf⟩ := parallel_spoke k h q r p o
  have gj : g ≠ j := by intro eq; subst j; exact db (m.colour.symm.trans s.colour)
  have big : Big I x := fun small => three_too_many (atMost_del small r.ex)
    s.left m.left ⟨r.fx,Ne.symm r.diff⟩ gj gf jf
  refine ⟨big,g,j,z,w,s.left.1,s.right.1,m.left.1,m.right.1,s.left.2,gf,
    m.left.2,jf,gj,s.zx,m.zx,s.zy,m.zy,?_⟩
  by_cases zw : z = w
  · exact Or.inl zw
  have a' := fan_two p (sub_ends (sub_del I e) q) (blocked k q r.ex r.ey r.ne) r.ne
    s.zx s.zy m.zx m.zy zw s.left s.right m.left m.right u
    (show Free (Without I e) c y (c g) from s.colour.symm ▸ v)
    (show Free (Without I e) c y (c j) from m.colour.symm ▸ o)
  exact Or.inr (a'.imp big_full big_full)

end Majority.Chain

namespace Majority.Split
open Majority.Chain
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w : V} {f g : α}
  {x y : AuxNode V α} {P Q : α → Prop} {J : Relation V α}

theorem big_direct (h : System B W S) (m : Inc B W P (.inl v)) (n : Inc B W P (.inl w))
    (vw : v ≠ w) (a : (B.atV v).d = 4) (b : (B.atV w).d = 4) :
    ∃ f, joins B f v w ∧ P = bundle B W f := by
  obtain ⟨mv,f,i,rfl⟩ := branch_iff.mp m
  obtain ⟨mw,g,j,q⟩ := branch_iff.mp n
  rcases (bundle_eq h).mp q with r|r
  · subst g
    exact ⟨f,⟨mv,mw,vw,i,j⟩,rfl⟩
  rcases tied_sites h r mv i mw j with t|⟨_,t⟩
  · have := (h.temp _ _ _ _ t).2.1; omega
  omega

theorem low_double (h : System B W S) (r : Double (Inc B W) P Q x y) :
    AtMost (Inc B W) x 3 ∨ AtMost (Inc B W) y 3 := by
  by_cases a : AtMost (Inc B W) x 3
  · exact Or.inl a
  right
  apply Classical.byContradiction
  intro b
  obtain ⟨v,rfl,_,dv⟩ := big_branch h a
  obtain ⟨w,rfl,_,dw⟩ := big_branch h b
  have n : v ≠ w := fun eq => r.ne (congrArg Sum.inl eq)
  obtain ⟨f,i,rfl⟩ := big_direct h r.ex r.ey n dv dw
  obtain ⟨g,j,rfl⟩ := big_direct h r.fx r.fy n dv dw
  exact r.diff (congrArg (bundle B W) (h.simple _ _ _ _ i j))

def Risk (I : Relation V α) (P : α → Prop) :=
  ∃ Q x y, Double I P Q x y ∧ Big I x ∧ AtMost I y 3 ∧
    ∃ R T z w, I R x ∧ I R z ∧ I T x ∧ I T w ∧
      R ≠ P ∧ R ≠ Q ∧ T ≠ P ∧ T ≠ Q ∧ R ≠ T ∧
      z ≠ x ∧ w ≠ x ∧ z ≠ y ∧ w ≠ y ∧ (z = w ∨ Big I z ∨ Big I w)

def Remainder (I : Relation V α) (P : α → Prop) (x : AuxNode V α) := I P x ∧ ¬ Risk I P

theorem sub_residual (I : Relation V α) : Subedges I (Remainder I) :=
  ⟨fun _ _ m => m.1,fun _ _ _ a b => ⟨b,a.2⟩⟩

theorem double_sub {K : Relation V α} (s : Subedges J K) (r : Double K P Q x y) :
    Double J P Q x y :=
  ⟨r.diff,r.ne,s.sub _ _ r.ex,s.sub _ _ r.ey,s.sub _ _ r.fx,s.sub _ _ r.fy⟩

theorem risk_of_critical (h : System B W S) (s : Subedges (Inc B W) J) (k : Critical J)
    (r : Double J P Q x y) (l : AtMost (Inc B W) y 3) : Risk (Inc B W) P := by
  obtain ⟨bx,R,T,z,w,i,j,a,b,rp,rq,tp,tq,rt,zx,wx,zy,wy,t⟩ :=
    critical_double k (sub_bound s (bounded_inc h)) (sub_ends s (inc_ends h)) r (sub_small s l)
  exact ⟨Q,x,y,double_sub s r,fun m => bx (sub_small s m),l,R,T,z,w,
    s.sub _ _ i,s.sub _ _ j,s.sub _ _ a,s.sub _ _ b,rp,rq,tp,tq,rt,zx,wx,zy,wy,
    t.imp id (Or.imp (fun q m => q (sub_small s m)) (fun q m => q (sub_small s m)))⟩

theorem residual_proper (h : System B W S) (p : SimpleParts B W) :
    Colourable (Remainder (Inc B W)) := by
  apply Classical.byContradiction
  intro bad
  have cov : Supported (Remainder (Inc B W)) (allBundles B W) :=
    fun e v a => supported_inc h e v a.1
  obtain ⟨K,t,k⟩ := critical _ cov bad
  have s := sub_trans (sub_residual _) t
  by_cases a : Simple K
  · exact k.bad (p K s a)
  obtain ⟨P,Q,x,y,r⟩ := nonsimple a
  apply (t.sub _ _ r.ex).2
  rcases low_double h (double_sub s r) with l|l
  · exact risk_of_critical h s k r.rev l
  exact risk_of_critical h s k r l

def RestoreGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (B : Net V α) (W : Wiring V α) (S : α → V → Prop), System B W S →
      Colourable (Remainder (Inc B W)) → ∃ c, Seed B W S c

theorem of_restore (core : RestoreGoal) : Conjecture14 := by
  apply of_parallel
  intro V α _ _ _ _ B W S h p
  exact core V α B W S h (residual_proper h p)

end Majority.Split


namespace Majority.Chain
variable {E V : Type} {I : E → V → Prop} {e f g i j : E} {x y : V}

theorem four_cover (l : AtMost I x 4) (a : I e x) (b : I f x) (d : I g x) (t : I i x)
    (ef : e ≠ f) (eg : e ≠ g) (ei : e ≠ i) (fg : f ≠ g) (fi : f ≠ i) (gi : g ≠ i)
    (m : I j x) : j = e ∨ j = f ∨ j = g ∨ j = i := by
  by_cases u : j = e
  · exact Or.inl u
  by_cases v : j = f
  · exact Or.inr (Or.inl v)
  by_cases w : j = g
  · exact Or.inr (Or.inr (Or.inl w))
  by_cases z : j = i
  · exact Or.inr (Or.inr (Or.inr z))
  have s := atMost_del (atMost_del l a) (show Without I e f x from ⟨b,Ne.symm ef⟩)
  exact False.elim (three_too_many s ⟨⟨d,Ne.symm eg⟩,Ne.symm fg⟩
    ⟨⟨t,Ne.symm ei⟩,Ne.symm fi⟩ ⟨⟨m,u⟩,v⟩ gi (Ne.symm w) (Ne.symm z))

end Majority.Chain

namespace Majority.Split
open Majority.Chain
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z : V} {f g a b : α}
  {x y : AuxNode V α} {P Q : α → Prop}

structure Duplex (B : Net V α) (W : Wiring V α) (v w : V) (f a b : α) : Prop where
  high : (B.atV v).d = 4
  low : (B.atV w).d = 3
  edge : joins B f v w
  mark : W .mark v a w b

def Flag (B : Net V α) (W : Wiring V α) (v w : V) (f a b : α) :=
  Duplex B W v w f a b ∧
  ((∃ z g i j, w ≠ z ∧ Duplex B W v z g i j) ∨
    (∃ z g, joins B g v z ∧ (B.atV z).d = 4))

def Removed (B : Net V α) (W : Wiring V α) (P : α → Prop) :=
  ∃ v w f a b, Flag B W v w f a b ∧ (P = bundle B W f ∨ P = bundle B W a)

theorem direct_vs_mark (h : System B W S) (d : (B.atV v).d = 4)
    (r : joins B f v w) (i : Inc B W P (.inl v)) (j : Inc B W P (.inl w))
    (n : P ≠ bundle B W f) : ∃ a b, W .mark v a w b ∧ P = bundle B W a := by
  obtain ⟨mv,a,l,rfl⟩ := branch_iff.mp i
  obtain ⟨mw,b,t,q⟩ := branch_iff.mp j
  rcases (bundle_eq h).mp q with eq|u
  · subst b
    have e := h.simple a f v w ⟨mv,mw,r.2.2.1,l,t⟩ r
    exact False.elim (n (congrArg (bundle B W) e))
  rcases tied_sites h u mv l mw t with s|s
  · have := (h.temp _ _ _ _ s).2.1; omega
  exact ⟨a,b,s.1,rfl⟩

theorem duplex_from_double (h : System B W S) (d : (B.atV v).d = 4)
    (l : (B.atV w).d = 3) (r : joins B f v w) (t : Double (Inc B W) P Q (.inl v) (.inl w))
    (p : bundle B W f = P ∨ bundle B W f = Q) :
    ∃ a b, Duplex B W v w f a b ∧ (P = bundle B W f ∨ P = bundle B W a) := by
  rcases p with eq|eq
  · subst P
    obtain ⟨a,b,m,_⟩ := direct_vs_mark h d r t.fx t.fy (Ne.symm t.diff)
    exact ⟨a,b,⟨d,l,r,m⟩,Or.inl rfl⟩
  subst Q
  obtain ⟨a,b,m,e⟩ := direct_vs_mark h d r t.ex t.ey t.diff
  exact ⟨a,b,⟨d,l,r,m⟩,Or.inr e⟩

theorem two_targets (h : System B W S)
    (j : joins B f v w)
    (r : Double (Inc B W) P Q (.inl v) y)
    {R T : α → Prop} {u t : AuxNode V α}
    (i : Inc B W R (.inl v)) (k : Inc B W R u)
    (s : Inc B W T (.inl v)) (a : Inc B W T t)
    (rp : R ≠ P) (rq : R ≠ Q) (tp : T ≠ P) (tq : T ≠ Q) (rt : R ≠ T)
    (un : u ≠ .inl v) (tn : t ≠ .inl v) :
    ((bundle B W f = P ∨ bundle B W f = Q) ∧ Sum.inl w = y) ∨
    (bundle B W f = R ∧ Sum.inl w = u) ∨ (bundle B W f = T ∧ Sum.inl w = t) := by
  have c : Inc B W (bundle B W f) (.inl v) := .branch j.1 j.2.2.2.1
  have other : ∀ {A b}, Inc B W A b → b ≠ .inl v → bundle B W f = A → Sum.inl w = b := by
    intro A b m n eq
    subst A
    exact inc_ends h _ _ _ _ c (.branch j.2.1 j.2.2.2.2) m
      (fun z => j.2.2.1 (Sum.inl.inj z)) (Ne.symm n)
  rcases four_cover (show AtMost (Inc B W) (.inl v) 4 from bounded_inc h _)
    r.ex r.fx i s r.diff (Ne.symm rp) (Ne.symm tp) (Ne.symm rq) (Ne.symm tq) rt c with q|q|q|q
  · exact Or.inl ⟨Or.inl q,other r.ey (Ne.symm r.ne) q⟩
  · exact Or.inl ⟨Or.inr q,other r.fy (Ne.symm r.ne) q⟩
  · exact Or.inr (Or.inl ⟨q,other k un q⟩)
  exact Or.inr (Or.inr ⟨q,other a tn q⟩)

theorem side_risk (h : System B W S) (d : (B.atV v).d = 4) (m : (B.atV w).d = 3)
    (j : joins B f v w) (r : Double (Inc B W) P Q (.inl v) (.inl w))
    (p : bundle B W f = P ∨ bundle B W f = Q)
    (l : (B.atV z).d = 3) (a : joins B g v z) (n : w ≠ z)
    {R T : α → Prop} {u t : AuxNode V α}
    (i : Inc B W R (.inl v)) (k : Inc B W R u)
    (s : Inc B W T (.inl v)) (b : Inc B W T t) (rt : R ≠ T)
    (un : u ≠ .inl v) (tn : t ≠ .inl v)
    (q : (bundle B W g = R ∧ Sum.inl z = u) ∨ (bundle B W g = T ∧ Sum.inl z = t))
    (risk : u = t ∨ Big (Inc B W) u ∨ Big (Inc B W) t) : Removed B W P := by
  obtain ⟨e,o,c,eq⟩ := duplex_from_double h d m j r p
  refine ⟨v,w,f,e,o,⟨c,?_⟩,eq⟩
  rcases risk with same|big|big
  · subst t
    have zu : Sum.inl z = u := q.elim (fun a => a.2) (fun a => a.2)
    subst u
    have pair : Double (Inc B W) R T (.inl v) (.inl z) := ⟨rt,Ne.symm un,i,k,s,b⟩
    obtain ⟨y,x,t,_⟩ := duplex_from_double h d l a pair (q.imp And.left And.left)
    exact Or.inl ⟨z,g,y,x,n,t⟩
  · obtain ⟨x,rfl,_,dx⟩ := big_branch h big
    obtain ⟨y,t,_⟩ := big_direct h i k (fun e => un (congrArg Sum.inl e.symm)) d dx
    exact Or.inr ⟨x,y,t,dx⟩
  · obtain ⟨x,rfl,_,dx⟩ := big_branch h big
    obtain ⟨y,t,_⟩ := big_direct h s b (fun e => tn (congrArg Sum.inl e.symm)) d dx
    exact Or.inr ⟨x,y,t,dx⟩

theorem risk_removed (h : System B W S) (a : Risk (Inc B W) P) : Removed B W P := by
  obtain ⟨Q,x,y,r,bx,_,R,T,u,t,i,k,s,b,rp,rq,tp,tq,rt,un,tn,_,_,p⟩ := a
  obtain ⟨v,rfl,mv,d⟩ := big_branch h bx
  obtain ⟨f,g,w,z,_,n,j,m,l,o⟩ := h.two v mv d
  have one := two_targets h j r i k s b rp rq tp tq rt un tn
  have two := two_targets h l r i k s b rp rq tp tq rt un tn
  rcases one with ⟨a,eq⟩|a
  · subst y
    have c := two.resolve_left (fun q => n (Sum.inl.inj q.2.symm))
    exact side_risk h d m j r a o l n i k s b rt un tn c p
  rcases two with ⟨c,eq⟩|c
  · subst y
    exact side_risk h d o l r c m j (Ne.symm n) i k s b rt un tn a p
  have low : AtMost (Inc B W) u 3 ∧ AtMost (Inc B W) t 3 ∧ u ≠ t := by
    rcases a with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rcases c with ⟨_,q⟩|⟨_,q⟩
    · exact False.elim (n (Sum.inl.inj q.symm))
    · subst t; exact ⟨small_branch h m,small_branch h o,fun e => n (Sum.inl.inj e)⟩
    · subst u; exact ⟨small_branch h o,small_branch h m,fun e => n (Sum.inl.inj e.symm)⟩
    · exact False.elim (n (Sum.inl.inj q.symm))
  exact False.elim (p.elim low.2.2 (fun z => z.elim (fun q => q low.1) (fun q => q low.2.1)))

def Retained (B : Net V α) (W : Wiring V α) (P : α → Prop) (x : AuxNode V α) :=
  Inc B W P x ∧ ¬ Removed B W P

theorem retained_proper (h : System B W S) (p : Colourable (Remainder (Inc B W))) :
    Colourable (Retained B W) := by
  obtain ⟨c,q⟩ := p
  exact ⟨c,fun x e f i j => q x e f ⟨i.1,fun t => i.2 (risk_removed h t)⟩
    ⟨j.1,fun t => j.2 (risk_removed h t)⟩⟩

def DuplexGoal : Prop :=
  ∀ (V α : Type) [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
    (B : Net V α) (W : Wiring V α) (S : α → V → Prop), System B W S →
      Colourable (Retained B W) → ∃ c, Seed B W S c

theorem of_duplex (core : DuplexGoal) : Conjecture14 := by
  apply of_restore
  intro V α _ _ _ _ B W S h p
  exact core V α B W S h (retained_proper h p)

end Majority.Split


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z : V} {f g a b : α}
  {L : List α}

def OrderStar (B : Net V α) (v : V) (L : List α) :=
  ∀ p : α → Bool, tally (B.atV v).edges p = tally L p

theorem OrderStar.mem (t : OrderStar B v L) (i : α) : i ∈ (B.atV v).edges ↔ i ∈ L := by
  have u : ∀ M : List α, i ∈ M ↔ 0 < tally M (fun j => j == i) := by
    intro M
    refine ⟨tally_pos,?_⟩
    intro r
    obtain ⟨j,m⟩ := List.exists_mem_of_length_pos r
    obtain ⟨d,q⟩ := List.mem_filter.mp m
    exact (eq_of_beq q) ▸ d
  rw [u,u,t]

theorem OrderStar.hits_eq (t : OrderStar B v L) (c : α → C) (i : C) :
    hits c (B.atV v).edges i = hits c L i := by
  rw [hits_filter,hits_filter,t]

theorem OrderStar.off_eq (t : OrderStar B v L) (c : α → C) (f : α) (i : C) :
    off B c v f i = hits c (L.filter (fun g => g != f)) i := by
  unfold off
  rw [hits_filter,hits_filter]
  change tally ((B.atV v).edges.filter (fun g => g != f)) _ = _
  rw [tally_double,tally_double,t]

theorem extract_one (L : List α) (f : α) (m : f ∈ L) :
    ∃ M : List α, M.length + 1 = L.length ∧
      (∀ a ∈ L, a ≠ f → a ∈ M) ∧ ∀ p, tally L p = bit (p f) + tally M p := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rcases List.mem_cons.mp m with eq|j
    · subst a
      exact ⟨L,rfl,fun _ n t => (List.mem_cons.mp n).resolve_left t,fun p => tally_cons L p f⟩
    obtain ⟨M,u,q,r⟩ := ih j
    refine ⟨a::M,by simp [u],?_,?_⟩
    · intro g i n
      exact List.mem_cons.mpr ((List.mem_cons.mp i).imp id (fun e => q _ e n))
    intro p
    rw [tally_cons,tally_cons,r]; omega

theorem order_four (h : System B W S) (_m : v ∈ B.vs) (d : (B.atV v).d = 4)
    (i : f ∈ (B.atV v).edges) (j : g ∈ (B.atV v).edges)
    (k : a ∈ (B.atV v).edges) (l : b ∈ (B.atV v).edges)
    (fg : f ≠ g) (fa : f ≠ a) (fb : f ≠ b) (ga : g ≠ a) (gb : g ≠ b) (ab : a ≠ b) :
    OrderStar B v [f,g,a,b] := by
  have len : (B.atV v).edges.length = 4 := by simpa [Cell.d,h.plainB v] using d
  obtain ⟨M,r,s,t⟩ := extract_one _ _ i
  obtain ⟨N,u,q,o⟩ := extract_one _ _ (s _ j (Ne.symm fg))
  obtain ⟨K,x,y,z⟩ := extract_one _ _ (q _ (s _ k (Ne.symm fa)) (Ne.symm ga))
  have eq := one_list (show K.length = 1 by omega)
    (y _ (q _ (s _ l (Ne.symm fb)) (Ne.symm gb)) (Ne.symm ab))
  intro p
  rw [t,o,z,eq,tally_cons (x:=f),tally_cons (x:=g),tally_cons (x:=a)]

theorem order_three (h : System B W S) (m : v ∈ B.vs) (d : (B.atV v).d = 3)
    (i : f ∈ (B.atV v).edges) (j : g ∈ (B.atV v).edges) (fg : f ≠ g) :
    ∃ a, OrderStar B v [f,g,a] ∧ a ≠ f ∧ a ≠ g := by
  have len : (B.atV v).edges.length = 3 := by simpa [Cell.d,h.plainB v] using d
  obtain ⟨M,r,s,t⟩ := extract_one _ _ i
  obtain ⟨N,u,_,o⟩ := extract_one _ _ (s _ j (Ne.symm fg))
  obtain ⟨a,eq⟩ : ∃ a, N = [a] := by
    have l : N.length = 1 := by omega
    cases N with
    | nil => contradiction
    | cons a b => exact ⟨a,one_list l (by simp)⟩
  have p : OrderStar B v [f,g,a] := by
    intro b
    rw [t,o,eq,tally_cons (x:=f),tally_cons (x:=g)]
  have l := h.once v m f i
  have k := h.once v m g j
  rw [p] at l k
  refine ⟨a,p,?_,?_⟩ <;> intro q <;> subst a <;>
    simp [tally_cons,bit,fg,Ne.symm fg,tally,List.filter_cons] at l k

end Majority.Split


namespace Majority.Split
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y : V}
  {f g a b i j l : α} {k : Kind}

theorem wire_direct_ne (h : System B W S) (t : W k v a w b)
    (r : joins B f v z) : f ≠ a := by
  intro eq; subst f
  exact r.2.2.1 (h.single _ _ _ _ _ t z r.2.1 r.2.2.2.2).symm

theorem join_ne (h : System B W S) (r : joins B f v w) (t : joins B g v z)
    (n : w ≠ z) : f ≠ g := by
  intro e; subst g
  exact n (h.unique _ _ _ _ r t)

theorem low_slots (h : System B W S) (r : Duplex B W v w f a b) :
    ∃ e, OrderStar B w [f,b,e] ∧ e ≠ f ∧ e ≠ b :=
  order_three h r.edge.2.1 r.low r.edge.2.2.2.2 (h.inc _ _ _ _ _ (h.rev _ _ _ _ _ r.mark)).2.1
    (wire_direct_ne h (h.rev _ _ _ _ _ r.mark) (flip_join r.edge))

structure Twin (B : Net V α) (W : Wiring V α) (v w : V) (f a b : α)
    (z : V) (g i j : α) : Prop where
  one : Duplex B W v w f a b
  two : Duplex B W v z g i j
  ne : w ≠ z

structure Solo (B : Net V α) (W : Wiring V α) (v w : V) (f a b : α)
    (z : V) (g : α) (y : V) (l : α) : Prop where
  pair : Duplex B W v w f a b
  ne : w ≠ z
  other : joins B g v z
  low : (B.atV z).d = 3
  upper : joins B l v y
  high : (B.atV y).d = 4

theorem Twin.slots (t : Twin B W v w f a b z g i j) (h : System B W S) :
    OrderStar B v [f,a,g,i] := by
  have r := t.one
  have s := t.two
  exact order_four h r.edge.1 r.high r.edge.2.2.2.1 (h.inc _ _ _ _ _ r.mark).2.1
    s.edge.2.2.2.1 (h.inc _ _ _ _ _ s.mark).2.1 (wire_direct_ne h r.mark r.edge)
    (join_ne h r.edge s.edge t.ne) (wire_direct_ne h s.mark r.edge)
    (Ne.symm (wire_direct_ne h r.mark s.edge))
    (by intro eq; subst i; exact t.ne (h.det _ _ _ _ _ _ _ _ r.mark s.mark).2.1)
    (wire_direct_ne h s.mark s.edge)

theorem Solo.slots (t : Solo B W v w f a b z g y l) (h : System B W S) :
    OrderStar B v [f,a,g,l] := by
  have r := t.pair
  have wy : w ≠ y := by intro eq; subst y; have := r.low; have := t.high; omega
  have zy : z ≠ y := by intro eq; subst y; have := t.low; have := t.high; omega
  exact order_four h r.edge.1 r.high r.edge.2.2.2.1 (h.inc _ _ _ _ _ r.mark).2.1
    t.other.2.2.2.1 t.upper.2.2.2.1 (wire_direct_ne h r.mark r.edge)
    (join_ne h r.edge t.other t.ne) (join_ne h r.edge t.upper wy)
    (Ne.symm (wire_direct_ne h r.mark t.other)) (Ne.symm (wire_direct_ne h r.mark t.upper))
    (join_ne h t.other t.upper zy)

theorem group_cases (h : System B W S) (r : Flag B W v w f a b) :
    (∃ z g i j, Twin B W v w f a b z g i j) ∨ (∃ z g y l, Solo B W v w f a b z g y l) := by
  rcases r with ⟨p,⟨z,g,i,j,n,s⟩|⟨y,l,q,d⟩⟩
  · exact Or.inl ⟨z,g,i,j,p,s,n⟩
  obtain ⟨u,t,x,z,_,xz,m,dx,n,dz⟩ := h.two v p.edge.1 p.high
  by_cases wx : w = x
  · subst x
    exact Or.inr ⟨z,t,y,l,p,xz,n,dz,q,d⟩
  exact Or.inr ⟨x,u,y,l,p,wx,m,dx,q,d⟩

theorem Solo.only_high (t : Solo B W v w f a b z g y l) (h : System B W S)
    {x : V} {e : α} (r : joins B e v x) (d : (B.atV x).d = 4) : e = l ∧ x = y := by
  have m := (t.slots h).mem e |>.mp r.2.2.2.1
  simp at m
  rcases m with eq|eq|eq|eq
  · subst e
    have := h.unique _ _ _ _ r t.pair.edge
    subst x; have := t.pair.low; omega
  · exact False.elim (wire_direct_ne h t.pair.mark r eq)
  · subst e
    have := h.unique _ _ _ _ r t.other
    subst x; have := t.low; omega
  subst e
  exact ⟨rfl,h.unique _ _ _ _ r t.upper⟩

end Majority.Split


namespace Majority.Split

def TwinData (u v p q t r : C) :=
  light [p,q,u] ∧ light [t,r,v] ∧
  (∀ i, count [p,q,t,r] i ≤ 2) ∧ light [q,t,r] ∧ light [p,q,r]

def SoloData (u e l : C) (swap : Bool) (p q r : C) :=
  light [p,r,u] ∧ (∀ i, count [p,q,e,l] i ≤ 2) ∧ light [p,q,l] ∧
  (∀ i, count [q,e,l] i = 2 → swap = false ∧ count [r,u] i = 0) ∧
  (∀ i, count [p,q,e] i = 2 → i = e ∧ u ≠ e ∧ u ≠ l) ∧
  (q ≠ r → count [p,e,l] r ≤ 1) ∧
  (q ≠ r → (swap = false ∧ count [p,u] q = 0) ∨ (swap = true ∧ u = q))

instance instLight (L : List C) : Decidable (light L) := by unfold light; infer_instance

instance instTwin (u v p q t r : C) : Decidable (TwinData u v p q t r) := by
  unfold TwinData; infer_instance

instance instSolo (u e l : C) (s : Bool) (p q r : C) :
    Decidable (SoloData u e l s p q r) := by
  unfold SoloData; infer_instance

local instance exC (p : C → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (¬ ∀ i, ¬ p i) ⟨fun h => Classical.byContradiction (fun n => h (fun i m => n ⟨i,m⟩)),
    fun ⟨i,m⟩ h => h i m⟩

set_option maxHeartbeats 1500000 in
theorem twin_data : ∀ u v : C, ∃ p q t r, TwinData u v p q t r := by decide

set_option maxHeartbeats 2000000 in
theorem solo_data : ∀ u e l : C, ∀ swap : Bool, e ≠ l →
    ∃ p q r, SoloData u e l swap p q r := by decide


/-- The order on colours breaks a tie between the two ends of an isolated
edge joining affected quartic vertices. -/
def adjusted (e u d v l : C) : C :=
  if e ≠ d then l else if u = e ∨ v = e then l else if u.val ≤ v.val then u else v

theorem adjusted_sym : ∀ e u d v l : C, adjusted e u d v l = adjusted d v e u l := by decide

theorem adjusted_ok : ∀ e u d v l : C, e ≠ l → d ≠ l →
    e ≠ adjusted e u d v l ∧
    (e = d → u ≠ e → v ≠ d → u = adjusted e u d v l ∨ v = adjusted e u d v l) := by decide

theorem no_double_conflict {u e d v l p q r x y z i : C} {s t : Bool}
    (a : SoloData u e (adjusted e u d v l) s p q r)
    (b : SoloData v d (adjusted e u d v l) t x y z)
    (el : e ≠ l) (dl : d ≠ l)
    (j : count [p,q,e] i = 2) (k : count [x,y,d] i = 2) : False := by
  obtain ⟨eq,ue,ul⟩ := a.2.2.2.2.1 i j
  obtain ⟨id,vd,vl⟩ := b.2.2.2.2.1 i k
  exact ((adjusted_ok e u d v l el dl).2 (eq.symm.trans id) ue vd).elim ul vl

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

def Kept (B : Net V α) (W : Wiring V α) (f : α) := ¬ Removed B W (bundle B W f)
def Top (B : Net V α) (W : Wiring V α) (v : V) := ∃ w f a b, Flag B W v w f a b
def Mate (B : Net V α) (W : Wiring V α) (w : V) := ∃ v f a b, Flag B W v w f a b

theorem direct_ends (h : System B W S) (t : joins B f v w) (m : x ∈ B.vs)
    (n : f ∈ (B.atV x).edges) : x = v ∨ x = w := by
  by_cases q : x = v
  · exact Or.inl q
  exact Or.inr (h.unique f v x w ⟨t.1,m,Ne.symm q,t.2.2.2.1,n⟩ t)

theorem wire_not_direct (h : System B W S) (t : W k v a w b)
    (u : joins B f x y) : f ≠ a := by
  intro eq; subst f
  exact u.2.2.1 ((h.single _ _ _ _ _ t x u.1 u.2.2.2.1).trans
    (h.single _ _ _ _ _ t y u.2.1 u.2.2.2.2).symm)

theorem Duplex.tie (t : Duplex B W v w f a b) : Collapse B W v a w b :=
  Or.inr ⟨t.mark,Or.inr t.low⟩

theorem removed_labels (h : System B W S) (q : ¬ Kept B W e) :
    ∃ v w f a b, Flag B W v w f a b ∧ (e = f ∨ e = a ∨ e = b) := by
  obtain ⟨v,w,f,a,b,t,n⟩ := Classical.byContradiction q
  refine ⟨v,w,f,a,b,t,?_⟩
  rcases n with n|n
  · exact Or.inl (shared_bundle h t.1.edge n)
  rcases (bundle_eq h).mp n.symm with rfl|u
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr (tie_det h u ⟨v,w,t.1.tie⟩))

theorem direct_removed (h : System B W S) (q : ¬ Kept B W e) (j : joins B e v w)
    (d : (B.atV v).d = 4) : ∃ a b, Flag B W v w e a b := by
  obtain ⟨x,y,f,a,b,t,n⟩ := removed_labels h q
  rcases n with rfl|rfl|rfl
  · rcases direct_ends h t.1.edge j.1 j.2.2.2.1 with eq|eq
    · subst x
      have := h.unique _ _ _ _ j t.1.edge
      subst y; exact ⟨_,_,t⟩
    subst y; have := t.1.low; omega
  · exact False.elim (wire_not_direct h t.1.mark j rfl)
  exact False.elim (wire_not_direct h (h.rev _ _ _ _ _ t.1.mark) j rfl)

theorem wire_removed (h : System B W S) (q : ¬ Kept B W e) (t : W k v e w g) :
    k = .mark ∧ ((∃ f, Flag B W v w f e g) ∨ ∃ f, Flag B W w v f g e) := by
  obtain ⟨x,y,f,a,b,u,n⟩ := removed_labels h q
  rcases n with rfl|rfl|rfl
  · exact False.elim (wire_not_direct h t u.1.edge rfl)
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := wire_det h t u.1.mark
    exact ⟨rfl,Or.inl ⟨_,u⟩⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := wire_det h t (h.rev _ _ _ _ _ u.1.mark)
  exact ⟨rfl,Or.inr ⟨_,u⟩⟩

theorem ordinary_kept (h : System B W S) (m : v ∈ B.vs)
    (n : ¬ Top B W v) (u : ¬ Mate B W v) (p : e ∈ (B.atV v).edges) : Kept B W e := by
  apply Classical.byContradiction
  intro q
  obtain ⟨x,y,f,a,b,t,l⟩ := removed_labels h q
  have bad : v = x ∨ v = y := by
    rcases l with rfl|rfl|rfl
    · exact direct_ends h t.1.edge m p
    · exact Or.inl (h.single _ _ _ _ _ t.1.mark _ m p)
    exact Or.inr (h.single _ _ _ _ _ (h.rev _ _ _ _ _ t.1.mark) _ m p)
  rcases bad with rfl|rfl
  · exact n ⟨_,_,_,_,t⟩
  exact u ⟨_,_,_,_,t⟩

def Last (B : Net V α) (w : V) (f b e : α) :=
  OrderStar B w [f,b,e] ∧ e ≠ f ∧ e ≠ b

theorem Last.mem (t : Last B w f b e) : e ∈ (B.atV w).edges :=
  (t.1.mem _).mpr (by simp)

theorem low_unique (h : System B W S) (t : Duplex B W v w f a b) (p : Last B w f b e)
    (q : Duplex B W x w g i j) : v = x ∧ f = g := by
  have m := (p.1.mem g).mp q.edge.2.2.2.2
  have n := (p.1.mem j).mp (h.inc _ _ _ _ _ (h.rev _ _ _ _ _ q.mark)).2.1
  have gb := wire_not_direct h (h.rev _ _ _ _ _ t.mark) q.edge
  have fj := wire_not_direct h (h.rev _ _ _ _ _ q.mark) t.edge
  have gj := wire_not_direct h (h.rev _ _ _ _ _ q.mark) q.edge
  simp at m n
  have eq : g = f := by
    rcases m with l|l|l
    · exact l
    · contradiction
    rcases n with r|r|r
    · exact False.elim (fj r.symm)
    · subst j
      have vx := (wire_det h (h.rev _ _ _ _ _ t.mark) (h.rev _ _ _ _ _ q.mark)).2.2.1
      subst x; exact h.simple _ _ _ _ q.edge t.edge
    exact False.elim (gj (l.trans r.symm))
  subst g
  have vx := h.unique _ _ _ _ (flip_join t.edge) (flip_join q.edge)
  subst x
  exact ⟨rfl,rfl⟩

theorem flag_unique (h : System B W S) (t : Flag B W v w f a b)
    (q : Duplex B W x w g i j) : v = x ∧ f = g ∧ a = i ∧ b = j := by
  obtain ⟨e,p⟩ := low_slots h t.1
  obtain ⟨rfl,rfl⟩ := low_unique h t.1 p q
  have eq : i = a := by
    rcases group_cases h t with ⟨z,l,m,n,s⟩|⟨z,l,y,o,s⟩
    · have r := ((s.slots h).mem i).mp (h.inc _ _ _ _ _ q.mark).2.1
      simp at r
      rcases r with r|r|r|r
      · exact False.elim (wire_not_direct h q.mark q.edge r.symm)
      · exact r
      · exact False.elim (wire_not_direct h q.mark s.two.edge r.symm)
      · subst i; exact False.elim (s.ne (wire_det h q.mark s.two.mark).2.2.1)
    have r := ((s.slots h).mem i).mp (h.inc _ _ _ _ _ q.mark).2.1
    simp at r
    rcases r with r|r|r|r
    · exact False.elim (wire_not_direct h q.mark q.edge r.symm)
    · exact r
    · exact False.elim (wire_not_direct h q.mark s.other r.symm)
    exact False.elim (wire_not_direct h q.mark s.upper r.symm)
  subst i
  exact ⟨rfl,rfl,rfl,(wire_det h t.1.mark q.mark).2.2.2⟩

theorem last_kept (h : System B W S) (t : Flag B W v w f a b) (p : Last B w f b e) :
    Kept B W e := by
  apply Classical.byContradiction
  intro l
  obtain ⟨x,y,g,i,j,q,n⟩ := removed_labels h l
  have m := t.1.edge.2.1
  have low := t.1.low
  have high := q.1.high
  have wy : w = y := by
    rcases n with r|r|r
    · subst g
      rcases direct_ends h q.1.edge m p.mem with eq|eq
      · subst x; omega
      exact eq
    · subst i
      have := h.single _ _ _ _ _ q.1.mark _ m p.mem
      subst x; omega
    subst j
    exact h.single _ _ _ _ _ (h.rev _ _ _ _ _ q.1.mark) _ m p.mem
  subst y
  obtain ⟨rfl,rfl,rfl,rfl⟩ := flag_unique h t q.1
  rcases n with r|r|r
  · exact p.2.1 r
  · subst e; exact t.1.edge.2.2.1 (h.single _ _ _ _ _ t.1.mark _ m p.mem).symm
  exact p.2.2 r

theorem Solo.flag (t : Solo B W v w f a b z g y l) : Flag B W v w f a b :=
  ⟨t.pair,Or.inr ⟨y,l,t.upper,t.high⟩⟩

theorem Solo.only_mark (t : Solo B W v w f a b z g y l) (h : System B W S)
    (q : W k v i x j) : i = a ∧ x = w ∧ j = b := by
  have m := ((t.slots h).mem i).mp (h.inc _ _ _ _ _ q).2.1
  simp at m
  rcases m with n|n|n|n
  · exact False.elim (wire_not_direct h q t.pair.edge n.symm)
  · subst i; exact ⟨rfl,(wire_det h q t.pair.mark).2.2⟩
  · exact False.elim (wire_not_direct h q t.other n.symm)
  exact False.elim (wire_not_direct h q t.upper n.symm)

theorem Solo.kept (t : Solo B W v w f a b z g y l) (h : System B W S) :
    Kept B W g ∧ Kept B W l := by
  constructor
  · apply Classical.byContradiction
    intro q
    obtain ⟨_,_,u⟩ := direct_removed h q t.other t.pair.high
    exact t.ne (t.only_mark h u.1.mark).2.1.symm
  apply Classical.byContradiction
  intro q
  obtain ⟨_,_,u⟩ := direct_removed h q t.upper t.pair.high
  have := t.high
  have := u.1.low
  omega

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

def Bid (B : Net V α) (W : Wiring V α) (v y : V) (l g e : α) :=
  ∃ w f a b z, Solo B W v w f a b z g y l ∧ Last B w f b e

theorem Bid.edge (t : Bid B W v y l g e) : joins B l v y := by
  obtain ⟨_,_,_,_,_,s,_⟩ := t
  exact s.upper

theorem Bid.high (t : Bid B W v y l g e) : (B.atV v).d = 4 := by
  obtain ⟨_,_,_,_,_,s,_⟩ := t
  exact s.pair.high

theorem Bid.top (t : Bid B W v y l g e) : Top B W v := by
  obtain ⟨_,_,_,_,_,s,_⟩ := t
  exact ⟨_,_,_,_,s.flag⟩

theorem Bid.unique (t : Bid B W v y l g e) (h : System B W S) (u : Bid B W v y l i j) :
    g = i ∧ e = j := by
  obtain ⟨w,f,a,b,z,s,p⟩ := t
  obtain ⟨w',f',a',b',z',s',p'⟩ := u
  obtain ⟨rfl,rfl,rfl⟩ := s.only_mark h s'.pair.mark
  have eq := h.simple _ _ _ _ s.pair.edge s'.pair.edge
  subst f'
  have m := ((s.slots h).mem i).mp s'.other.2.2.2.1
  have n := (p.1.mem j).mp p'.mem
  simp at m n
  constructor
  · rcases m with q|q|q|q
    · exact False.elim (join_ne h s.pair.edge s'.other s'.ne q.symm)
    · exact False.elim (wire_not_direct h s.pair.mark s'.other q)
    · exact q.symm
    subst i
    have := h.unique _ _ _ _ s'.other s.upper
    subst z'
    have := s'.low
    have := s.high
    omega
  exact ((n.resolve_left p'.2.1).resolve_left p'.2.2).symm

def Meet (B : Net V α) (W : Wiring V α) (l : α) :=
  ∃ v y g e i j, Bid B W v y l g e ∧ Bid B W y v l i j

theorem Meet.inc (h : System B W S) (t : Meet B W l) (m : x ∈ B.vs)
    (n : l ∈ (B.atV x).edges) : Top B W x ∧ (B.atV x).d = 4 := by
  obtain ⟨_,_,_,_,_,_,p,q⟩ := t
  rcases direct_ends h p.edge m n with rfl|rfl
  · exact ⟨p.top,p.high⟩
  exact ⟨q.top,q.high⟩

theorem Meet.no_wire (h : System B W S) (t : Meet B W l) (r : W k v l w b) : False := by
  obtain ⟨_,_,_,_,_,_,p,_⟩ := t
  exact wire_not_direct h r p.edge rfl

theorem Meet.not_low (h : System B W S) (t : Meet B W l) (m : x ∈ B.vs)
    (n : l ∈ (B.atV x).edges) (d : (B.atV x).d = 3) : False := by
  have := (t.inc h m n).2
  omega

structure Calibrate (B : Net V α) (W : Wiring V α) (c d : α → C) : Prop where
  fixed : ∀ l, ¬ Meet B W l → d l = c l
  change : ∀ v y l g e i j, Bid B W v y l g e → Bid B W y v l i j →
    d l = adjusted (c g) (c e) (c i) (c j) (c l)

theorem calibrate (h : System B W S) (c : α → C) : ∃ d, Calibrate B W c d := by
  have q : ∀ l, ∃ t, (¬ Meet B W l → t = c l) ∧
      ∀ v y g e i j, Bid B W v y l g e → Bid B W y v l i j →
        t = adjusted (c g) (c e) (c i) (c j) (c l) := by
    intro l
    by_cases m : Meet B W l
    · obtain ⟨v,y,g,e,i,j,a,b⟩ := m
      refine ⟨adjusted (c g) (c e) (c i) (c j) (c l),fun n => (n ⟨_,_,_,_,_,_,a,b⟩).elim,?_⟩
      intro x z r s t u p q
      rcases direct_ends h a.edge p.edge.1 p.edge.2.2.2.1 with k|k
      · subst x
        have := h.unique _ _ _ _ p.edge a.edge
        subst z
        obtain ⟨rfl,rfl⟩ := a.unique h p
        obtain ⟨rfl,rfl⟩ := b.unique h q
        rfl
      subst x
      have := h.unique _ _ _ _ p.edge b.edge
      subst z
      obtain ⟨rfl,rfl⟩ := b.unique h p
      obtain ⟨rfl,rfl⟩ := a.unique h q
      exact adjusted_sym ..
    exact ⟨c l,fun _ => rfl,fun _ _ _ _ _ _ a b => (m ⟨_,_,_,_,_,_,a,b⟩).elim⟩
  exact ⟨fun l => Classical.choose (q l),fun l => (Classical.choose_spec (q l)).1,
    fun v y l => (Classical.choose_spec (q l)).2 v y⟩

theorem bid_fixed (h : System B W S) (s : Calibrate B W c d)
    (p : Bid B W v y l g e) : d g = c g ∧ d e = c e := by
  obtain ⟨w,f,a,b,z,t,q⟩ := p
  exact ⟨s.fixed _ (fun n => n.not_low h t.other.2.1 t.other.2.2.2.2 t.low),
    s.fixed _ (fun n => n.not_low h t.pair.edge.2.1 q.mem t.pair.low)⟩

def DistinctBids (B : Net V α) (W : Wiring V α) (c : α → C) :=
  ∀ v y l g e, Bid B W v y l g e → c g ≠ c l

theorem still_distinct (h : System B W S) (s : Calibrate B W c d) (p : DistinctBids B W c) :
    DistinctBids B W d := by
  intro v y l g e a
  rw [(bid_fixed h s a).1]
  by_cases q : Meet B W l
  · obtain ⟨x,z,i,j,k,r,t,u⟩ := q
    have other : ∃ m n, Bid B W y v l m n := by
      rcases direct_ends h a.edge t.edge.1 t.edge.2.2.2.1 with m|m
      · subst x; have := h.unique _ _ _ _ t.edge a.edge; subst z; exact ⟨_,_,u⟩
      subst x; have := h.unique _ _ _ _ t.edge (flip_join a.edge); subst z; exact ⟨_,_,t⟩
    obtain ⟨m,n,b⟩ := other
    rw [s.change _ _ _ _ _ _ _ a b]
    exact (adjusted_ok _ _ _ _ _ (p _ _ _ _ _ a) (p _ _ _ _ _ b)).1
  rw [s.fixed _ q]
  exact p _ _ _ _ _ a

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

def Balanced (B : Net V α) (W : Wiring V α) (c : α → C) :=
  ∀ v y l g e i j, Bid B W v y l g e → Bid B W y v l i j →
    c g = c i → c e ≠ c g → c j ≠ c i → c e = c l ∨ c j = c l

structure BasePaint (B : Net V α) (W : Wiring V α) (c : α → C) : Prop where
  clean : ∀ v ∈ B.vs, ¬ Top B W v → ¬ Mate B W v → Clean B c v
  apart : ∀ v f w g, W .apart v f w g → c f ≠ c g
  tied : ∀ v f w g, Collapse B W v f w g → c f = c g
  sep : DistinctBids B W c
  balance : Balanced B W c

theorem kept_wire (h : System B W S) (t : W k v f w g) (n : k ≠ .mark) :
    Kept B W f := Classical.byContradiction (fun q => n (wire_removed h q t).1)

theorem base_exists (h : System B W S) (p : Colourable (Retained B W)) :
    ∃ c, BasePaint B W c := by
  obtain ⟨b,t⟩ := p
  let c := pull B W b
  have inj : ∀ v ∈ B.vs, ∀ e ∈ (B.atV v).edges, ∀ f ∈ (B.atV v).edges,
      Kept B W e → Kept B W f → c e = c f → e = f :=
    fun v m _ i _ j a q u => bundle_inj h m i j (t _ _ _ ⟨.branch m i,a⟩ ⟨.branch m j,q⟩ u)
  have sep : DistinctBids B W c := by
    rintro v y l g e ⟨w,f,a,b,z,s,_⟩ q
    have eq := inj v s.other.1 g s.other.2.2.2.1 l s.upper.2.2.2.1
      (s.kept h).1 (s.kept h).2 q
    subst g
    have := h.unique _ _ _ _ s.other s.upper
    subst z; have := s.low; have := s.high; omega
  obtain ⟨d,r⟩ := calibrate h c
  refine ⟨d,?_,?_,?_,still_distinct h r sep,?_⟩
  · intro v m n a
    apply clean_of_inj h m
    intro e i f j q
    rw [r.fixed _ (fun t => n (t.inc h m i).1),r.fixed f (fun t => n (t.inc h m j).1)] at q
    exact inj _ m _ i _ j (ordinary_kept h m n a i) (ordinary_kept h m n a j) q
  · intro v f w g u
    have s := h.rev _ _ _ _ _ u
    rw [r.fixed _ (fun z => z.no_wire h u),r.fixed _ (fun z => z.no_wire h s)]
    have a := kept_wire h u (by decide)
    have l := kept_wire h s (by decide)
    obtain ⟨m,i,n⟩ := h.inc _ _ _ _ _ u
    by_cases q : v = w
    · subst w
      exact fun z => n (inj v m f i g (h.inc _ _ _ _ _ s).2.1 a l z)
    have x : Wing W f g := ⟨v,w,u,q⟩
    have y : Inc B W (bundle B W g) (.inr (hub f g)) := by
      rw [hub_rev]
      exact .middle (wing_rev h x)
    exact fun z => n (wing_free h x (t _ _ _ ⟨.middle x,a⟩ ⟨y,l⟩ z))
  · intro v f w g a
    obtain ⟨_,u,_⟩ := collapse_wire a
    rw [r.fixed _ (fun z => z.no_wire h u),r.fixed _ (fun z => z.no_wire h (h.rev _ _ _ _ _ u))]
    exact equal_pull h a b
  · intro v y l g e i j a u
    obtain ⟨g1,e1⟩ := bid_fixed h r a
    obtain ⟨i1,j1⟩ := bid_fixed h r u
    rw [g1,e1,i1,j1,r.change _ _ _ _ _ _ _ a u]
    exact (adjusted_ok _ _ _ _ _ (sep _ _ _ _ _ a) (sep _ _ _ _ _ u)).2

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

abbrev Ink (V : Type) := V → V → C × C × C

inductive Write (B : Net V α) (W : Wiring V α) (p : Ink V) : α → C → Prop
  | direct {v₀ w₀ f₀ a₀ b₀} : Flag B W v₀ w₀ f₀ a₀ b₀ → Write B W p f₀ (p v₀ w₀).1
  | upper {v₀ w₀ f₀ a₀ b₀} : Flag B W v₀ w₀ f₀ a₀ b₀ → Write B W p a₀ (p v₀ w₀).2.1
  | lower {v₀ w₀ f₀ a₀ b₀} : Flag B W v₀ w₀ f₀ a₀ b₀ → Write B W p b₀ (p v₀ w₀).2.2

variable {p : Ink V}

theorem written_once (h : System B W S) {t u : C} (m : Write B W p e t) (n : Write B W p e u) :
    t = u := by
  cases m with
  | @direct v w _ a b r =>
    cases n with
    | @direct x y _ i j s =>
      rcases direct_ends h r.1.edge s.1.edge.1 s.1.edge.2.2.2.1 with q|q
      · subst x
        rw [h.unique _ _ _ _ r.1.edge s.1.edge]
      subst x; have := r.1.low; have := s.1.high; omega
    | upper s => exact False.elim (wire_not_direct h s.1.mark r.1.edge rfl)
    | lower s => exact False.elim (wire_not_direct h (h.rev _ _ _ _ _ s.1.mark) r.1.edge rfl)
  | upper r =>
    cases n with
    | direct s => exact False.elim (wire_not_direct h r.1.mark s.1.edge rfl)
    | upper s =>
      obtain ⟨i,_,j,_⟩ := wire_det h r.1.mark s.1.mark
      rw [i,j]
    | lower s =>
      obtain ⟨i,_⟩ := wire_det h r.1.mark (h.rev _ _ _ _ _ s.1.mark)
      have := r.1.high; rw [i] at this; have := s.1.low; omega
  | lower r =>
    cases n with
    | direct s => exact False.elim (wire_not_direct h (h.rev _ _ _ _ _ r.1.mark) s.1.edge rfl)
    | upper s =>
      obtain ⟨i,_⟩ := wire_det h (h.rev _ _ _ _ _ r.1.mark) s.1.mark
      have := r.1.low; rw [i] at this; have := s.1.high; omega
    | lower s =>
      obtain ⟨i,_,j,_⟩ := wire_det h (h.rev _ _ _ _ _ r.1.mark) (h.rev _ _ _ _ _ s.1.mark)
      rw [i,j]

theorem write_removed (h : System B W S) {t : C} (m : Write B W p e t) :
    Removed B W (bundle B W e) := by
  cases m with
  | direct r => exact ⟨_,_,_,_,_,r,Or.inl rfl⟩
  | upper r => exact ⟨_,_,_,_,_,r,Or.inr rfl⟩
  | lower r =>
    exact ⟨_,_,_,_,_,r,Or.inr ((bundle_eq h).mpr (Or.inr ⟨_,_,collapse_rev h r.1.tie⟩))⟩

structure Painted (B : Net V α) (W : Wiring V α) (p : Ink V) (c d : α → C) : Prop where
  fixed : ∀ e, Kept B W e → d e = c e
  ink : ∀ v w f a b, Flag B W v w f a b → (d f,d a,d b) = p v w

theorem paint (h : System B W S) (p : Ink V) (c : α → C) : ∃ d, Painted B W p c d := by
  have t : ∀ e, ∃ i, (Kept B W e → i = c e) ∧ ∀ j, Write B W p e j → i = j := by
    intro e
    by_cases q : ∃ j, Write B W p e j
    · obtain ⟨j,r⟩ := q
      exact ⟨j,fun n => (n (write_removed h r)).elim,fun _ => written_once h r⟩
    exact ⟨c e,fun _ => rfl,fun _ r => (q ⟨_,r⟩).elim⟩
  refine ⟨fun e => Classical.choose (t e),fun e => (Classical.choose_spec (t e)).1,?_⟩
  intro v w f a b r
  rw [(Classical.choose_spec (t f)).2 _ (.direct r),(Classical.choose_spec (t a)).2 _ (.upper r),
    (Classical.choose_spec (t b)).2 _ (.lower r)]

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

inductive Filled (B : Net V α) (W : Wiring V α) (S : α → V → Prop) (d : α → C) (v : V) : Prop
  | twin {w₀ f₀ a₀ b₀ z₀ g₀ i₀ j₀ e₀ r₀} :
    Twin B W v w₀ f₀ a₀ b₀ z₀ g₀ i₀ j₀ → Last B w₀ f₀ b₀ e₀ → Last B z₀ g₀ j₀ r₀ →
    d a₀ = d b₀ → d i₀ = d j₀ → TwinData (d e₀) (d r₀) (d f₀) (d a₀) (d g₀) (d i₀) → Filled B W S d v
  | solo {w₀ f₀ a₀ b₀ z₀ g₀ y₀ l₀ e₀} :
    Solo B W v w₀ f₀ a₀ b₀ z₀ g₀ y₀ l₀ → Last B w₀ f₀ b₀ e₀ →
    SoloData (d e₀) (d g₀) (d l₀) (decide (S e₀ w₀)) (d f₀) (d a₀) (d b₀) → Filled B W S d v

theorem Twin.first (t : Twin B W v w f a b z g i j) : Flag B W v w f a b :=
  ⟨t.one,Or.inl ⟨_,_,_,_,t.ne,t.two⟩⟩
theorem Twin.second (t : Twin B W v w f a b z g i j) : Flag B W v z g i j :=
  ⟨t.two,Or.inl ⟨_,_,_,_,Ne.symm t.ne,t.one⟩⟩

theorem local_ink (h : System B W S) (t : BasePaint B W c) (v : V) :
    ∃ q : V → C × C × C, ∀ p : Ink V, p v = q → ∀ d, Painted B W p c d →
      Top B W v → Filled B W S d v := by
  by_cases n : Top B W v
  · obtain ⟨w,f,a,b,s⟩ := n
    obtain ⟨e,u⟩ := low_slots h s.1
    rcases group_cases h s with ⟨z,g,i,j,m⟩|⟨z,g,y,l,m⟩
    · obtain ⟨r,o⟩ := low_slots h m.two
      obtain ⟨k,q,x,y,data⟩ := twin_data (c e) (c r)
      refine ⟨fun z' => if z' = w then (k,q,q) else (x,y,y),?_⟩
      intro p eq d a' _
      have l := a'.ink _ _ _ _ _ m.first
      have n := a'.ink _ _ _ _ _ m.second
      simp [eq] at l
      simp [eq,Ne.symm m.ne] at n
      refine .twin m u o (l.2.1.trans l.2.2.symm) (n.2.1.trans n.2.2.symm) ?_
      rw [l.1,l.2.1,n.1,n.2.1,a'.fixed e (last_kept h m.first u),a'.fixed r (last_kept h m.second o)]
      exact data
    obtain ⟨k,q,x,data⟩ := solo_data (c e) (c g) (c l) (decide (S e w))
      (t.sep v y l g e ⟨w,f,a,b,z,m,u⟩)
    refine ⟨fun _ => (k,q,x),?_⟩
    intro p eq d a' _
    have n := a'.ink _ _ _ _ _ m.flag
    rw [eq] at n
    simp only [Prod.mk.injEq] at n
    refine .solo m u ?_
    rw [n.1,n.2.1,n.2.2,a'.fixed e (last_kept h s u),a'.fixed g (m.kept h).1,
      a'.fixed l (m.kept h).2]
    exact data
  exact ⟨fun _ => (0,0,0),fun _ _ _ _ m => (n m).elim⟩

structure CompletePaint (B : Net V α) (W : Wiring V α) (S : α → V → Prop) (d : α → C) : Prop where
  filled : ∀ v, Top B W v → Filled B W S d v
  clean : ∀ v ∈ B.vs, ¬ Top B W v → ¬ Mate B W v → Clean B d v
  apart : ∀ v f w g, W .apart v f w g → d f ≠ d g
  tied : ∀ v f w g, Collapse B W v f w g → Kept B W f → d f = d g
  balance : Balanced B W d

theorem complete_paint (h : System B W S) (t : BasePaint B W c) :
    ∃ d, CompletePaint B W S d := by
  let p : Ink V := fun v => Classical.choose (local_ink h t v)
  obtain ⟨d,a⟩ := paint h p c
  refine ⟨d,fun v => Classical.choose_spec (local_ink h t v) p rfl d a,?_,?_,?_,?_⟩
  · intro v m n u i
    have same : Same B d c v := fun e j => a.fixed e (ordinary_kept h m n u j)
    rw [star_hits same]
    exact t.clean v m n u i
  · intro v f w g r
    rw [a.fixed f (kept_wire h r (by decide)),a.fixed g (kept_wire h (h.rev _ _ _ _ _ r) (by decide))]
    exact t.apart _ _ _ _ r
  · intro v f w g r k
    have kg : Kept B W g := by
      unfold Kept
      rw [← (bundle_eq h).mpr (Or.inr (show Tie B W f g from ⟨_,_,r⟩))]
      exact k
    rw [a.fixed f k,a.fixed g kg]
    exact t.tied _ _ _ _ r
  · intro v y l g e i j r s
    have fixed : ∀ {v y l g e}, Bid B W v y l g e → d g = c g ∧ d e = c e ∧ d l = c l := by
      rintro _ _ _ _ _ ⟨_,_,_,_,_,m,u⟩
      exact ⟨a.fixed _ (m.kept h).1,a.fixed _ (last_kept h m.flag u),a.fixed _ (m.kept h).2⟩
    obtain ⟨dg,de,dl⟩ := fixed r
    obtain ⟨di,dj,_⟩ := fixed s
    rw [dg,de,dl,di,dj]
    exact t.balance _ _ _ _ _ _ _ r s

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

theorem slots_first (h : System B W S) (m : v ∈ B.vs) (t : OrderStar B v [f,a,g,l])
    (c : α → C) (q : C) : off B c v f q = count [c a,c g,c l] q := by
  have n := sys_count h m ((t.mem f).mpr (by simp)) c q
  rw [t.hits_eq,hits_filter,tally_cons] at n
  change _ = hits c [a,g,l] q
  rw [hits_filter]
  omega

theorem slots_second (h : System B W S) (m : v ∈ B.vs) (t : OrderStar B v [f,a,g,l])
    (c : α → C) (q : C) : off B c v a q = count [c f,c g,c l] q := by
  have n := sys_count h m ((t.mem a).mpr (by simp)) c q
  rw [t.hits_eq,hits_filter,tally_cons,tally_cons] at n
  change _ = hits c [f,g,l] q
  rw [hits_filter,tally_cons]
  omega

theorem slots_third (h : System B W S) (m : v ∈ B.vs) (t : OrderStar B v [f,a,g,l])
    (c : α → C) (q : C) : off B c v g q = count [c f,c a,c l] q := by
  have n := sys_count h m ((t.mem g).mpr (by simp)) c q
  rw [t.hits_eq,hits_filter,tally_cons,tally_cons,tally_cons] at n
  change _ = hits c [f,a,l] q
  rw [hits_filter,tally_cons,tally_cons]
  omega

theorem slots_fourth (h : System B W S) (m : v ∈ B.vs) (t : OrderStar B v [f,a,g,l])
    (c : α → C) (q : C) : off B c v l q = count [c f,c a,c g] q := by
  have n := sys_count h m ((t.mem l).mpr (by simp)) c q
  rw [t.hits_eq,hits_filter,tally_cons,tally_cons,tally_cons,tally_cons] at n
  change _ = hits c [f,a,g] q
  rw [hits_filter,tally_cons,tally_cons,tally_cons]
  omega

theorem low_first (h : System B W S) (m : w ∈ B.vs) (t : Last B w f b e)
    (c : α → C) (q : C) : off B c w f q = count [c b,c e] q := by
  have n := sys_count h m ((t.1.mem f).mpr (by simp)) c q
  rw [t.1.hits_eq,hits_filter,tally_cons] at n
  change _ = hits c [b,e] q
  rw [hits_filter]
  omega

theorem low_second (h : System B W S) (m : w ∈ B.vs) (t : Last B w f b e)
    (c : α → C) (q : C) : off B c w b q = count [c f,c e] q := by
  have n := sys_count h m ((t.1.mem b).mpr (by simp)) c q
  rw [t.1.hits_eq,hits_filter,tally_cons,tally_cons] at n
  change _ = hits c [f,e] q
  rw [hits_filter,tally_cons]
  omega

theorem low_quiet (h : System B W S) (s : Duplex B W v w f a b)
    (t : Last B w f b e) (q : decide (S e w) = false) : Quiet S w := by
  intro i r
  have n := (t.1.mem i).mp (selected_site h r).2.1
  simp at n
  rcases n with n|n|n
  · subst i
    exact s.edge.2.2.1 ((selected_site h r).2.2.2 v s.edge.1 s.edge.2.2.2.1)
  · subst i
    exact wire_fixed h (h.rev _ _ _ _ _ s.mark) (by decide) r
  subst i
  exact (of_decide_eq_false q) r

theorem low_clean (t : Last B w f b e) (q : light [c f,c b,c e]) : Clean B c w := by
  intro i
  rw [t.1.hits_eq]
  exact q i

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

def MarkSafe (B : Net V α) (S : α → V → Prop) (c : α → C) (v : V) (a b : α) :=
  c a = c b ∨ ((B.atV v).d = 4 ∧ off B c v a (c b) ≤ 1) ∨ ProtectedAt B S c v a (c b)

def Covered (B : Net V α) (S : α → V → Prop) (c : α → C) (v w : V) (a b : α) :=
  Clean B c w ∧ MarkSafe B S c v a b ∧ MarkSafe B S c w b a

theorem solo_cover (h : System B W S) (s : Solo B W v w f a b z g y l)
    (t : Last B w f b e) (q : SoloData (c e) (c g) (c l) (decide (S e w)) (c f) (c a) (c b)) :
    Covered B S c v w a b := by
  refine ⟨low_clean t q.1,?_,?_⟩
  · by_cases eq : c a = c b
    · exact Or.inl eq
    refine Or.inr (Or.inl ⟨s.pair.high,?_⟩)
    rw [slots_second h s.pair.edge.1 (s.slots h)]
    exact q.2.2.2.2.2.1 eq
  · by_cases eq : c a = c b
    · exact Or.inl eq.symm
    right; right
    rcases q.2.2.2.2.2.2 eq with ⟨m,n⟩|⟨m,n⟩
    · exact Or.inl ⟨low_quiet h s.pair t m,(low_second h s.pair.edge.2.1 t _ _).trans n⟩
    exact Or.inr ⟨e,of_decide_eq_true m,n⟩

theorem covered (h : System B W S) (p : CompletePaint B W S c) (u : Flag B W v w f a b) :
    Covered B S c v w a b := by
  have t := p.filled v ⟨_,_,_,_,u⟩
  cases t with
  | @twin x f' a' b' z g i j e r s m n ab ij q =>
    have k := ((s.slots h).mem a).mp (h.inc _ _ _ _ _ u.1.mark).2.1
    simp at k
    rcases k with k|k|k|k
    · exact False.elim (wire_not_direct h u.1.mark s.one.edge k.symm)
    · subst a'
      obtain ⟨_,_,rfl,rfl⟩ := wire_det h u.1.mark s.one.mark
      refine ⟨low_clean m ?_,Or.inl ab,Or.inl ab.symm⟩
      rw [← ab]
      exact q.1
    · exact False.elim (wire_not_direct h u.1.mark s.two.edge k.symm)
    subst i
    obtain ⟨_,_,rfl,rfl⟩ := wire_det h u.1.mark s.two.mark
    refine ⟨low_clean n ?_,Or.inl ij,Or.inl ij.symm⟩
    rw [← ij]
    exact q.2.1
  | solo s m q =>
    obtain ⟨rfl,rfl,rfl⟩ := s.only_mark h u.1.mark
    exact solo_cover h s m q

theorem outside_clean (h : System B W S) (p : CompletePaint B W S c)
    (m : v ∈ B.vs) (n : ¬ Top B W v) : Clean B c v := by
  by_cases q : Mate B W v
  · obtain ⟨_,_,_,_,r⟩ := q
    exact (covered h p r).1
  exact p.clean _ m n q

theorem marked_safe (h : System B W S) (p : CompletePaint B W S c) (t : W .mark v a w b) :
    MarkSafe B S c v a b := by
  by_cases n : Kept B W a
  · obtain ⟨m,r,_⟩ := h.inc _ _ _ _ _ t
    by_cases q : (B.atV v).d = 3
    · exact Or.inl (p.tied v a w b (Or.inr ⟨t,Or.inl q⟩) n)
    have d : (B.atV v).d = 4 := by have := h.range _ m; omega
    have clean : ¬ Top B W v := by
      rintro ⟨x,f,i,j,u⟩
      have removed : ∀ {y g l e}, Flag B W v y g l e → a = l → False := by
        intro y g l e s eq
        subst l; exact n ⟨_,_,_,_,_,s,Or.inr rfl⟩
      rcases group_cases h u with ⟨z,g,l,e,s⟩|⟨z,g,y,l,s⟩
      · have k := ((s.slots h).mem a).mp r
        simp at k
        rcases k with k|k|k|k
        · exact wire_not_direct h t s.one.edge k.symm
        · exact removed s.first k
        · exact wire_not_direct h t s.two.edge k.symm
        exact removed s.second k
      exact removed u (s.only_mark h t).1
    exact Or.inr (Or.inl ⟨d,clean_off h m r (outside_clean h p m clean) _⟩)
  rcases (wire_removed h n t).2 with ⟨_,u⟩|⟨_,u⟩
  · exact (covered h p u).2.1
  exact (covered h p u).2.2

end Majority.Split


namespace Majority.Split
open Majority.Chain
open scoped Classical
variable {V α : Type} [DecidableEq V] [DecidableEq α] [BEq α] [LawfulBEq α]
  {B : Net V α} {W : Wiring V α} {S : α → V → Prop} {v w z y x : V}
  {f g a b i j l e r : α} {k : Kind} {c d : α → C}

theorem full_cap (h : System B W S) (p : CompletePaint B W S c) : BranchCap B c := by
  intro v m q
  by_cases n : Top B W v
  · cases p.filled v n with
    | twin t _ _ _ _ u =>
      have d := t.one.high
      rw [(t.slots h).hits_eq]
      exact ⟨fun _ => by omega,fun _ => u.2.2.1 q⟩
    | solo t _ u =>
      have d := t.pair.high
      rw [(t.slots h).hits_eq]
      exact ⟨fun _ => by omega,fun _ => u.2.1 q⟩
  have := outside_clean h p m n q
  omega

def Repetition (B : Net V α) (W : Wiring V α) (c : α → C) (v w : V) (l : α) (q : C) :=
  ∃ g e, Bid B W v w l g e ∧ q = c g ∧ c e ≠ c g ∧ c e ≠ c l

theorem repeated (h : System B W S) (p : CompletePaint B W S c) (t : joins B l v w)
    (q : C) (r : off B c v l q = 2) :
    ((B.atV w).d = 3 ∧ ProtectedAt B S c w l q) ∨
    ((B.atV w).d = 4 ∧ Repetition B W c v w l q) := by
  by_cases n : Top B W v
  · cases p.filled v n with
    | twin s _ _ _ _ u =>
      have z := ((s.slots h).mem l).mp t.2.2.2.1
      simp at z
      rcases z with k|k|k|k
      · subst l
        rw [slots_first h t.1 (s.slots h)] at r
        have := u.2.2.2.1 q
        omega
      · exact False.elim (wire_not_direct h s.one.mark t k)
      · subst l
        rw [slots_third h t.1 (s.slots h)] at r
        have := u.2.2.2.2 q
        omega
      exact False.elim (wire_not_direct h s.two.mark t k)
    | solo s m u =>
      have z := ((s.slots h).mem l).mp t.2.2.2.1
      simp at z
      rcases z with k|k|k|k
      · subst l
        have eq := h.unique _ _ _ _ t s.pair.edge
        subst w
        rw [slots_first h t.1 (s.slots h)] at r
        obtain ⟨a,b⟩ := u.2.2.2.1 q r
        exact Or.inl ⟨s.pair.low,Or.inl ⟨low_quiet h s.pair m a,
          (low_first h t.2.1 m c q).trans b⟩⟩
      · exact False.elim (wire_not_direct h s.pair.mark t k)
      · subst l
        rw [slots_third h t.1 (s.slots h)] at r
        have := u.2.2.1 q
        omega
      subst l
      have eq := h.unique _ _ _ _ t s.upper
      subst w
      rw [slots_fourth h t.1 (s.slots h)] at r
      exact Or.inr ⟨s.high,_,_,⟨_,_,_,_,_,s,m⟩,u.2.2.2.2.1 q r⟩
  have := clean_off h t.1 t.2.2.2.1 (outside_clean h p t.1 n) q
  omega

theorem full_seed (h : System B W S) (p : CompletePaint B W S c) : Seed B W S c := by
  refine ⟨full_cap h p,?_,fun _ _ _ _ => marked_safe h p,p.apart,?_⟩
  · intro l v w t q r
    rcases repeated h p t q r with ⟨_,u⟩|⟨d,g,e,a,i,j,k⟩
    · exact Or.inr u
    refine Or.inl ⟨d,?_⟩
    have n := off_bound h (full_cap h p) t.2.1 t.2.2.2.2 q
    by_cases b : off B c w l q = 2
    · rcases repeated h p (flip_join t) q b with ⟨s,_⟩|⟨_,_,_,u,o,m,z⟩
      · have := a.high; omega
      exact False.elim ((p.balance _ _ _ _ _ _ _ a u (i.symm.trans o) j m).elim k z)
    omega
  · intro v f w g t
    exact p.tied _ _ _ _ (Or.inl t) (kept_wire h t (by decide))

theorem duplex_complete : DuplexGoal := by
  intro V α _ _ _ _ B W S h p
  obtain ⟨c,t⟩ := base_exists h p
  obtain ⟨d,q⟩ := complete_paint h t
  exact ⟨d,full_seed h q⟩

end Majority.Split

namespace Majority
theorem strong_majority_four : Conjecture14 := Split.of_duplex Split.duplex_complete

end Majority


namespace Majority.Matrix
open Majority.Split

def verts : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (verts n).map Fin.succ

def card {α : Type} [BEq α] (L : List α) (a : α) := tally L (fun x => x == a)
variable {n : Nat} {α β : Type}

theorem none_card [BEq α] [LawfulBEq α] {L : List α} {x : α} (h : x ∉ L) :
    card L x = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro i m q
  exact h ((eq_of_beq q) ▸ m)

theorem card_map [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (L : List α) (f : α → β) (x : α) (inj : ∀ a ∈ L, f a = f x → a = x) :
    card (L.map f) (f x) = card L x := by
  unfold card tally
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro a m
  by_cases q : a = x
  · subst a; simp
  have t : f a ≠ f x := fun i => q (inj a m i)
  simp [beq_eq_false_iff_ne.mpr t,beq_eq_false_iff_ne.mpr q]

theorem verts_once (n : Nat) : ∀ i, card (verts n) i = 1 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : (0 : Fin (n+1)) ∉ (verts n).map Fin.succ := by
        intro m
        obtain ⟨j,_,q⟩ := List.mem_map.mp m
        exact Fin.succ_ne_zero j q
      rw [verts]
      unfold card
      rw [tally_cons,show tally ((verts n).map Fin.succ) (fun x => x == 0) = 0 from none_card h]
      simp [bit]
    · have u := card_map (verts n) Fin.succ j (fun _ _ q => Fin.succ_inj.mp q)
      rw [verts]
      unfold card at *
      rw [tally_cons,u,ih]
      simp [bit,Ne.symm (Fin.succ_ne_zero j)]

theorem in_verts (i : Fin n) : i ∈ verts n := by
  apply Classical.byContradiction
  intro m
  have a := none_card m
  rw [verts_once] at a
  contradiction

def pairs (n : Nat) := (verts n).flatMap (fun x => (verts n).map (fun y => (x,y)))

theorem pair_once (x y : Fin n) : card (pairs n) (x,y) = 1 := by
  have s : ∀ L : List (Fin n), card (L.flatMap (fun a => (verts n).map (fun b => (a,b)))) (x,y)
      = card L x := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      have t : card ((verts n).map (fun b => (a,b))) (x,y) = bit (a == x) := by
        by_cases q : a = x
        · subst a
          rw [card_map (verts n) (fun b => (x,b)) y (fun _ _ eq => (Prod.mk.inj eq).2),verts_once]
          simp [bit]
        have ne : (x,y) ∉ (verts n).map (fun b => (a,b)) := by simp [q]
        rw [none_card ne]; simp [bit,q]
      unfold card at *
      rw [List.flatMap_cons,tally_app,tally_cons,t,ih]
  exact (s _).trans (verts_once _ _)

theorem card_keep [BEq α] [LawfulBEq α] (L : List α) (p : α → Bool)
    (x : α) (m : p x = true) : card (L.filter p) x = card L x := by
  unfold card
  rw [tally_double]
  apply congrArg (tally L)
  funext y
  by_cases eq : y = x
  · subst y; simp [m]
  simp [eq]

def edges (G : Fin n → Fin n → Bool) : List (Edge n) :=
  (pairs n).filter (fun (x,y) => decide (x < y) && G x y)

def nbr (G : Fin n → Fin n → Bool) (x : Fin n) := (verts n).filter (G x)
def key (x y : Fin n) := if x < y then (x,y) else (y,x)

theorem edge_mem {G : Fin n → Fin n → Bool} {x y : Fin n} :
    (x,y) ∈ edges G ↔ x < y ∧ G x y = true := by
  have r : (x,y) ∈ pairs n := by
    apply Classical.byContradiction
    intro z
    have := none_card z
    rw [pair_once] at this; contradiction
  simp [edges,List.mem_filter,r]

theorem edge_once {G : Fin n → Fin n → Bool} {e : Edge n} (m : e ∈ edges G) :
    card (edges G) e = 1 := by
  obtain ⟨x,y⟩ := e
  unfold edges at *
  exact (card_keep (pairs n) (fun (u,v) => decide (u < v) && G u v) (x,y) (List.mem_filter.mp m).2).trans (pair_once x y)

theorem equal_tally [BEq α] [LawfulBEq α] (L M : List α)
    (same : ∀ i, card L i = card M i) (p : α → Bool) : tally L p = tally M p := by
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons x M =>
      have t := same x
      have u := tally_pos (show x ∈ x :: M by simp)
      change 0 = tally (x :: M) (fun y => y == x) at t
      omega
  | cons x L ih =>
    have m : x ∈ M := by
      apply Classical.byContradiction
      intro q
      have t := (same x).trans (none_card q)
      have := tally_pos (show x ∈ x :: L by simp)
      unfold card at t; omega
    classical
    obtain ⟨N,_,_,r⟩ := extract_one _ _ m
    have q : ∀ y, card L y = card N y := by
      intro y
      have a := same y
      unfold card at *
      rw [tally_cons,r] at a
      omega
    rw [tally_cons,r,ih N q]

variable {G : Fin n → Fin n → Bool}

theorem key_sym (x y : Fin n) : key x y = key y x := by
  unfold key
  split <;> split <;> simp_all <;> omega

theorem key_inj {x y z : Fin n} (q : key x y = key x z) : y = z := by
  unfold key at q
  split at q <;> split at q <;> simp at q <;> omega

theorem star_map (sym : ∀ x y, G x y = G y x) (loop : ∀ x, G x x = false)
    (x : Fin n) (p : Edge n → Bool) :
    tally (starAt (edges G) x) p = tally ((nbr G x).map (key x)) p := by
  apply equal_tally
  intro i
  have eq : i ∈ starAt (edges G) x ↔ i ∈ (nbr G x).map (key x) := by
    constructor
    · obtain ⟨u,v⟩ := i
      intro m
      obtain ⟨s,t⟩ := List.mem_filter.mp m
      obtain ⟨a,b⟩ := edge_mem.mp s
      simp [incident] at t
      rcases t with rfl|rfl
      · exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨in_verts _,b⟩,if_pos a⟩
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨in_verts _,(sym _ _).trans b⟩,
        if_neg (by omega)⟩
    · intro m
      obtain ⟨y,d,rfl⟩ := List.mem_map.mp m
      have a := (List.mem_filter.mp d).2
      have n : x ≠ y := by intro q; subst y; rw [loop] at a; contradiction
      unfold key
      split
      · exact List.mem_filter.mpr ⟨edge_mem.mpr ⟨by assumption,a⟩,by simp [incident]⟩
      exact List.mem_filter.mpr ⟨edge_mem.mpr ⟨by omega,(sym _ _).trans a⟩,by simp [incident]⟩
  by_cases m : i ∈ starAt (edges G) x
  · have s := edge_once (G:=G) (List.mem_filter.mp m).1
    have l := (List.mem_filter.mp m).2
    have u : card (starAt (edges G) x) i = 1 := (card_keep _ _ _ l).trans s
    obtain ⟨y,d,rfl⟩ := List.mem_map.mp (eq.mp m)
    rw [u,card_map _ _ _ (fun _ _ q => key_inj q)]
    exact ((card_keep (verts n) (G x) y (List.mem_filter.mp d).2).trans (verts_once _ _)).symm
  exact (none_card m).trans (none_card (fun q => m (eq.mpr q))).symm

theorem degree_eq (sym : ∀ x y, G x y = G y x) (loop : ∀ x, G x x = false) (x : Fin n) :
    degree (edges G) x = (nbr G x).length := by
  have t := star_map sym loop x (fun _ => true)
  have keep : ∀ L : List (Edge n), L.filter (fun _ => true) = L :=
    fun L => List.filter_eq_self.mpr (by simp)
  simpa only [tally,keep,List.length_map,degree,starAt] using t

theorem admissible_matrix (sym : ∀ x y, G x y = G y x) (loop : ∀ x, G x x = false)
    (ok : ∀ x y, G x y = true → (nbr G x).length = 1 → (nbr G y).length ≠ 2) :
    admissible (edges G) := by
  refine ⟨fun _ m => edge_once m,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨l,a⟩ := edge_mem.mp m
  have b := (sym y x).trans a
  have i := List.length_pos_of_mem (show y ∈ nbr G x from List.mem_filter.mpr ⟨in_verts _,a⟩)
  have j := List.length_pos_of_mem (show x ∈ nbr G y from List.mem_filter.mpr ⟨in_verts _,b⟩)
  have p := ok x y a
  have q := ok y x b
  refine ⟨l,?_⟩
  simp only [degree_eq sym loop]
  omega

def side (G : Fin n → Fin n → Bool) (x y : Fin n) :=
  (nbr G x).filter (fun z => z != y)

def around (G : Fin n → Fin n → Bool) (c : Fin n → Fin n → Fin 4) (x y : Fin n) :=
  (side G x y).map (c x) ++ (side G y x).map (c y)

theorem side_count (sym : ∀ x y, G x y = G y x) (loop : ∀ x, G x x = false)
    (x y : Fin n) (a : G x y = true) (p : Edge n → Bool) :
    tally (starAt (edges G) x) p = tally (side G x y) (fun z => p (key x z)) + bit (p (key x y)) := by
  have t := remove_one (nbr G x) y (fun z => p (key x z))
  have one : tally (nbr G x) (fun z => z == y) = 1 :=
    (card_keep _ _ _ a).trans (verts_once _ _)
  rw [one,Nat.mul_one] at t
  rw [star_map sym loop]
  simpa [tally,List.filter_map,Function.comp_def,side] using t.symm

theorem endpoint_count (sym : ∀ x y, G x y = G y x) (loop : ∀ x, G x x = false)
    (x y : Fin n) (a : G x y = true) (h : admissible (edges G)) (p : Edge n → Bool) :
    tally (side G x y) (fun z => p (key x z)) + tally (side G y x) (fun z => p (key y z)) =
    tally ((edges G).filter (adj (key x y))) p := by
  have b := (sym y x).trans a
  have n : x ≠ y := by intro q; subst y; rw [loop] at a; contradiction
  have m : key x y ∈ edges G := by
    unfold key
    split
    · exact edge_mem.mpr ⟨by assumption,a⟩
    exact edge_mem.mpr ⟨by omega,b⟩
  have q := neighbourhood _ h _ m p
  have u := side_count sym loop x y a p
  have v := side_count sym loop y x b p
  rw [key_sym y x] at v
  by_cases r : x < y
  · rw [show key x y = (x,y) from if_pos r] at *
    simp only at q
    omega
  rw [show key x y = (y,x) from if_neg r] at *
  simp only at q
  omega

/-- An independent statement using symmetric zero-diagonal adjacency matrices.
The open neighbourhood is built from two lists of other neighbours. -/
theorem four_for_matrices (G : Fin n → Fin n → Bool)
    (sym : ∀ x y, G x y = G y x) (loop : ∀ x, G x x = false)
    (ok : ∀ x y, G x y = true → (nbr G x).length = 1 → (nbr G y).length ≠ 2) :
    ∃ c : Fin n → Fin n → Fin 4, (∀ x y, c x y = c y x) ∧
      ∀ x y, G x y = true → ∀ i : Fin 4,
        2 * ((around G c x y).filter (fun j => j == i)).length ≤ (around G c x y).length := by
  have h := admissible_matrix sym loop ok
  obtain ⟨c,s⟩ := strong_majority_four n (edges G) h
  refine ⟨fun x y => c (key x y),fun x y => congrArg c (key_sym x y),?_⟩
  intro x y a i
  have ne : x ≠ y := by intro q; subst y; rw [loop] at a; contradiction
  have m : key x y ∈ edges G := by
    unfold key
    split
    · exact edge_mem.mpr ⟨by assumption,a⟩
    exact edge_mem.mpr ⟨by omega,(sym y x).trans a⟩
  have same := endpoint_count sym loop x y a h (fun e => c e == i)
  have size := endpoint_count sym loop x y a h (fun _ => true)
  have keep : ∀ {T : Type} (L : List T), L.filter (fun _ => true) = L :=
    fun L => List.filter_eq_self.mpr (by simp)
  simp only [tally,keep] at size
  simp only [tally] at same
  simp only [around,List.filter_append,List.length_append,List.filter_map,List.length_map,
    Function.comp_def]
  rw [same,size]
  exact s _ m i

end Majority.Matrix


namespace Majority


theorem paw_admissible : admissible paw := by unfold admissible; decide

def passes3 (a b d t : Fin 3) : Prop :=
  ∀ i : Fin 3,
    2 * ([b,d,t].filter (fun j => j == i)).length ≤ 3 ∧
    2 * ([a,d,t].filter (fun j => j == i)).length ≤ 3 ∧
    2 * ([a,b].filter (fun j => j == i)).length ≤ 2

instance (a b d t : Fin 3) : Decidable (passes3 a b d t) := by
  unfold passes3; infer_instance

theorem no_three : ∀ a b d t, ¬ passes3 a b d t := by decide

theorem paw_sharp : ¬ ∃ c : Edge 4 → Fin 3, ∀ e ∈ paw, ∀ i : Fin 3,
    2 * ((paw.filter (adj e)).filter (fun f => c f == i)).length ≤ (paw.filter (adj e)).length := by
  rintro ⟨c,h⟩
  apply no_three (c (0,1)) (c (0,2)) (c (0,3)) (c (1,2))
  intro i
  have a := h (0,1) (by decide) i
  have b := h (0,2) (by decide) i
  have d := h (0,3) (by decide) i
  rw [show paw.filter (adj (0,1)) = [(0,2),(0,3),(1,2)] by decide] at a
  rw [show paw.filter (adj (0,2)) = [(0,1),(0,3),(1,2)] by decide] at b
  rw [show paw.filter (adj (0,3)) = [(0,1),(0,2)] by decide] at d
  have mapped : ∀ L : List (Edge 4), ((L.map c).filter (fun j => j == i)).length =
      (L.filter (fun f => c f == i)).length := by
    intro L
    simp [List.filter_map,Function.comp_def]
  rw [← mapped] at a b d
  exact ⟨a,b,d⟩

theorem isolated_allowed : admissible (n:=2) [(0,1)] := by unfold admissible; decide
theorem two_edge_path_excluded : ¬ admissible (n:=3) [(0,1),(1,2)] := by unfold admissible; decide
theorem empty_allowed : admissible (n:=0) [] := by unfold admissible; decide

end Majority

#print axioms Majority.strong_majority_four
#print axioms Majority.paw_admissible
#print axioms Majority.paw_sharp
