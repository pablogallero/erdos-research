module
import Std.Tactic.BVDecide.LRAT

/-!
Checks an LRAT proof of a DIMACS formula with the verified checker of Lean's standard library
(`Std.Tactic.BVDecide.LRAT.check`, correct by `check_sound`). Trusted: this parser, the Lean
compiler, and the program that wrote the formula.

  python two_chains_induction.py cnf 10 f.cnf
  cadical --lrat --no-binary --quiet f.cnf f.lrat
  lake env lean --run scripts/diamond/lrat_check.lean f.cnf f.lrat
-/
open Std.Sat Std.Tactic.BVDecide.LRAT

example (p : Array IntAction) (f : CNF Nat) : check p f → f.Unsat := check_sound p f

def parseClause (line : String) : Except String (CNF.Clause Nat) := do
  let mut c : CNF.Clause Nat := .empty
  let mut closed := false
  for w in line.splitOn " " do
    let some k := w.toInt? | throw s!"bad literal {w}"
    if closed then throw "literal after 0"
    if k = 0 then closed := true else c := c.add (k.natAbs - 1) (decide (0 < k))
  unless closed do throw "no final 0"
  return c

public def main (args : List String) : IO UInt32 := do
  let [cnfFile, proofFile] := args | throw (IO.userError "usage: FILE.cnf FILE.lrat")
  let lines := ((← IO.FS.lines cnfFile).toList)
  let header :: rest := lines | throw (IO.userError "empty file")
  let mut clauses : Array (CNF.Clause Nat) := #[]
  for l in rest do
    clauses := clauses.push (← IO.ofExcept (parseClause l))
  let ["p", "cnf", _, m] := header.splitOn " " | throw (IO.userError "bad header")
  unless m.toNat? = some clauses.size do throw (IO.userError "wrong number of clauses")
  let proof ← loadLRATProof proofFile
  let ok := check proof ⟨clauses⟩
  IO.println s!"{clauses.size} clauses, {proof.size} proof steps: {if ok then "UNSAT, verified" else "NOT VERIFIED"}"
  return if ok then 0 else 1
