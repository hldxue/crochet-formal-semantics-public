import Std

namespace Crochet

/-- US single crochet, two sc in one base stitch, sc two together. -/
inductive Stitch where
  | sc | inc | dec
  deriving Repr, DecidableEq

def Stitch.cost : Stitch → Nat
  | .sc | .inc => 1
  | .dec => 2

/-- One entry per new stitch, containing its ordered parents in the previous row.
    The previous row is numbered from zero in the current working direction. -/
def Stitch.parents (s : Stitch) (i : Nat) : List (List Nat) :=
  match s with
  | .sc => [[i]]
  | .inc => [[i], [i]]
  | .dec => [[i, i + 1]]

abbrev Trace := List (List Nat)

def consumed : List Stitch → Nat
  | [] => 0
  | s :: ss => s.cost + consumed ss

def traceFrom (i : Nat) : List Stitch → Trace
  | [] => []
  | s :: ss => s.parents i ++ traceFrom (i + s.cost) ss

/-- Declarative exact coverage. Each rule accounts for one contiguous block. -/
inductive Fits : Nat → List Stitch → Prop where
  | done : Fits 0 []
  | next {n : Nat} {ss : List Stitch} (s : Stitch) :
      Fits n ss → Fits (s.cost + n) (s :: ss)

theorem fits_iff_consumed (n : Nat) (ss : List Stitch) :
    Fits n ss ↔ consumed ss = n := by
  constructor
  · intro h
    induction h with
    | done => rfl
    | next s _ ih => simp [consumed, ih]
  · intro h
    subst n
    induction ss with
    | nil => exact .done
    | cons s _ ih => exact .next s ih

instance (n : Nat) (ss : List Stitch) : Decidable (Fits n ss) :=
  decidable_of_iff (consumed ss = n) (fits_iff_consumed n ss).symm

def evalRow (n : Nat) (ss : List Stitch) : Option Trace :=
  if consumed ss = n then some (traceFrom 0 ss) else none

theorem evalRow_success_iff (n : Nat) (ss : List Stitch) :
    (evalRow n ss).isSome = true ↔ Fits n ss := by
  simp [evalRow, fits_iff_consumed]

/-- Outer list in row order, inner trace in working order. -/
def runRows (n : Nat) : List (List Stitch) → Option (List Trace)
  | [] => some []
  | r :: rs => do
    let t ← evalRow n r
    let rest ← runRows t.length rs
    return t :: rest

def ValidRows (n : Nat) : List (List Stitch) → Prop
  | [] => True
  | r :: rs => Fits n r ∧ ValidRows (traceFrom 0 r).length rs

theorem runRows_success_iff (n : Nat) (rs : List (List Stitch)) :
    (runRows n rs).isSome = true ↔ ValidRows n rs := by
  induction rs generalizing n with
  | nil => simp [runRows, ValidRows]
  | cons r rs ih =>
    by_cases h : consumed r = n
    · simp [runRows, evalRow, ValidRows, fits_iff_consumed, h]
      specialize ih (traceFrom 0 r).length
      cases he : runRows (traceFrom 0 r).length rs <;> simp_all
    · simp [runRows, evalRow, ValidRows, fits_iff_consumed, h]

instance (n : Nat) (rs : List (List Stitch)) : Decidable (ValidRows n rs) :=
  decidable_of_iff ((runRows n rs).isSome = true) (runRows_success_iff n rs)

end Crochet
