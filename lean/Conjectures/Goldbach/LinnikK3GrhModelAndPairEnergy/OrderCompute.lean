import Mathlib.Data.Nat.Factors

/-
Adapted from Andrew D. Droll and contributors (goldbach-frontier), Copyright 2026.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications: extracted pure-Mathlib order-average and singular-series components, sharded
decidable tile checks into parallel modules, and wrapped in local namespace K3OS.
-/

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS

section

namespace Goldbach.Linnik

set_option maxHeartbeats 4000000 in
def productGrid : ℕ := 1000000000

set_option maxHeartbeats 4000000 in
def roundUp (a b : ℕ) : ℕ := (a + b - 1) / b

set_option maxHeartbeats 4000000 in
def trialFactor (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if n < k * k then n else if HMod.hMod n k = 0 then k else trialFactor n (k + 2) fuel

set_option maxHeartbeats 4000000 in
def leastFactor (n : ℕ) : ℕ :=
  if n ≤ 131072 then
    if HMod.hMod n 2 = 0 then 2 else trialFactor n 3 181
  else Nat.minFac n

set_option maxHeartbeats 4000000 in
def primeTest (n : ℕ) : Bool := decide (2 ≤ n ∧ leastFactor n = n)

set_option maxHeartbeats 4000000 in
def factorList (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | fuel + 1 =>
    if n < 2 then [] else
      let q := leastFactor n
      q :: factorList (n / q) fuel

set_option maxHeartbeats 4000000 in
def powTwoMod (p k : ℕ) : ℕ :=
  Nat.binaryRec (HMod.hMod 1 p) (fun b _ u => if b then HMod.hMod (2 * u * u) p else HMod.hMod (u * u) p) k

set_option maxHeartbeats 4000000 in
def stripOrder (p : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | q :: qs, m =>
    stripOrder p qs (if HMod.hMod m q = 0 ∧ powTwoMod p (m / q) = 1 then m / q else m)

set_option maxHeartbeats 4000000 in
def primeOrder (p : ℕ) : ℕ :=
  let n := p - 1
  let factors := if n ≤ 131072 then factorList n 17 else n.primeFactorsList
  stripOrder p factors n

set_option maxHeartbeats 4000000 in
def foldOdds {α : Type} (step : α → ℕ → α) : ℕ → ℕ → α → α
  | 0, i, a => step a (2 * i + 1)
  | n + 1, i, a =>
    foldOdds step n (i + 2 ^ n) (foldOdds step n i a)

set_option maxHeartbeats 4000000 in
def twinStep (upper : Bool) (u p : ℕ) : ℕ :=
  if 2 < p ∧ primeTest p = true then
    let b := (p - 1) ^ 2
    let a := u * (b - 1)
    if upper then roundUp a b else a / b
  else u

set_option maxHeartbeats 4000000 in
def twinGridValue (upper : Bool) : ℕ := foldOdds (twinStep upper) 12 0 productGrid

inductive OrderGrid : ℕ → Type
  | value : ℕ → OrderGrid 0
  | halves {d : ℕ} : OrderGrid d → OrderGrid d → OrderGrid (d + 1)

namespace OrderGrid

set_option maxHeartbeats 4000000 in
def constant (u : ℕ) : (d : ℕ) → OrderGrid d
  | 0 => value u
  | d + 1 => halves (constant u d) (constant u d)

set_option maxHeartbeats 4000000 in
def get : {d : ℕ} → OrderGrid d → ℕ → ℕ
  | 0, value u, _ => u
  | d + 1, halves l r, i => if i < 2 ^ d then get l i else get r (i - 2 ^ d)

set_option maxHeartbeats 4000000 in
def update (p o : ℕ) : {d : ℕ} → OrderGrid d → (first : ℕ) → OrderGrid d
  | 0, value u, first =>
      value (if HMod.hMod first o = 0 then roundUp (u * (p - 1)) (p - 2) else u)
  | d + 1, halves l r, first =>
      if (first + 2 ^ (d + 1) - 1) / o = (first - 1) / o then halves l r
      else halves (update p o l first) (update p o r (first + 2 ^ d))

set_option maxHeartbeats 4000000 in
def moments : {d : ℕ} → OrderGrid d → (first : ℕ) → ℕ × ℕ
  | 0, value u, first => (u, first * u)
  | d + 1, halves l r, first =>
    let (a, b) := moments l first
    let (c, e) := moments r (first + 2 ^ d)
    (a + c, b + e)

end OrderGrid

set_option maxHeartbeats 4000000 in
def sampleEntry (p : ℕ) : Option (ℕ × ℕ) :=
  if 2 < p ∧ primeTest p = true then
    let o := primeOrder p
    if o ≤ 2 ^ 14 then some (p, o) else none
  else none

set_option maxHeartbeats 4000000 in
def orderEntries (start length : ℕ) : List (ℕ × ℕ) :=
  (List.range' start length).filterMap fun i => sampleEntry (2 * i + 1)

set_option maxHeartbeats 4000000 in
def orderTile (blocks : List (List (ℕ × ℕ))) (i : ℕ) : OrderGrid 8 :=
  blocks.foldl (fun g block => block.foldl (fun g (p, o) => g.update p o (256 * i + 1)) g)
    (OrderGrid.constant productGrid 8)

end Goldbach.Linnik

end

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS
