module

public import Std

@[expose] public section

namespace Majority
/-- Four colour labels. -/
abbrev C := Fin 4

-- An edge list without repetitions, in increasing endpoint order.
/-- Endpoint pair on n vertices. Admissibility requires strictly increasing endpoints. -/
abbrev Edge (n : Nat) := Fin n × Fin n
/-- A triangle with a single pendant edge at vertex zero. -/
def paw : List (Edge 4) := [(0,1),(0,2),(0,3),(1,2)]
/-- Whether v is one of the two endpoints. -/
def incident {n} (v : Fin n) (e : Edge n) : Bool := e.1 == v || e.2 == v
/-- Number of incident edges. -/
def degree {n} (E : List (Edge n)) (v : Fin n) := (E.filter (incident v)).length
/-- Distinct edges meeting at a vertex. -/
def adj {n} (e f : Edge n) : Bool :=
  e != f && (incident e.1 f || incident e.2 f)
/-- Simple edge list, with no adjacent degrees one and two. The sum test is equivalent since endpoints have positive degree. -/
def admissible {n} (E : List (Edge n)) : Prop :=
  (∀ f ∈ E, (E.filter (fun g => g == f)).length = 1) ∧ ∀ e ∈ E, e.1 < e.2 ∧ degree E e.1 + degree E e.2 ≠ 3
/-- At every edge, each colour fills at most half its open edge neighbourhood. -/
def strong {n} (E : List (Edge n)) (c : Edge n → C) : Prop :=
  ∀ e ∈ E, ∀ i : C,
    2 * ((E.filter (adj e)).filter (fun f => c f == i)).length ≤ (E.filter (adj e)).length
/-- Quantification over all orders and admissible edge lists, including the empty list. -/
def Conjecture14 : Prop :=
  ∀ n : Nat, ∀ E : List (Edge n), admissible E → ∃ c, strong E c

/-- Every admissible finite simple graph has a strong majority four-colouring. -/
theorem strong_majority_four : Conjecture14 := by sorry


/-- The example satisfies the same hypotheses as the universal assertion. -/
theorem paw_admissible : admissible paw := by sorry

/-- Three colours cannot suffice even for this example. -/
theorem paw_sharp : ¬ ∃ c : Edge 4 → Fin 3, ∀ e ∈ paw, ∀ i : Fin 3,
    2 * ((paw.filter (adj e)).filter (fun f => c f == i)).length ≤ (paw.filter (adj e)).length := by sorry
end Majority
